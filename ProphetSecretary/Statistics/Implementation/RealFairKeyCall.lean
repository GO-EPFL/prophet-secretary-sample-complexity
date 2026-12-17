import ProphetSecretary.Statistics.CalibratedKeyFairSchedule
import ProphetSecretary.Statistics.ScalarKeyWorkQuery
import ProphetSecretary.Statistics.CalibratedQueryExecution
import ProphetSecretary.Analysis.SixSampleCountedMap
import ProphetSecretary.Probability.FairBitUniform

/-! # Real-arithmetic execution of the actual fair-key scalar call

The public finite depth and finite fair-bit seed are the same as in the
statistical learner. Observed real values are clamped and stored; their size
and encoding do not enter the arithmetic-operation count.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n m : ℕ}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

private def realBitNumerator : List Bool → ℝ × ℕ
  | [] => (0,1)
  | a::l => let q := realBitNumerator l; (2*q.1+(if a then 1 else 0),q.2+5)

private lemma realBitNumerator_work (l : List Bool) : (realBitNumerator l).2=5*l.length+1 := by
  induction l <;> simp_all [realBitNumerator]; omega

private lemma realBitNumerator_value (b : ℕ) (bits : Fin b → Bool) :
    (realBitNumerator (List.ofFn bits)).1=((fairBitsIndex b bits).val:ℝ) := by
  induction b with
  | zero => simp [realBitNumerator,fairBitsIndex]
  | succ b ih =>
    simp only [List.ofFn_succ,realBitNumerator,ih,fairBitsIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    split <;> simp only [Nat.cast_one,Nat.cast_zero]

private def realBitGrid : ℕ → ℝ × ℕ
  | 0 => (1,1)
  | b+1 => let q := realBitGrid b; (2*q.1,q.2+2)

private lemma realBitGrid_value (b : ℕ) : (realBitGrid b).1=(2:ℝ)^b := by
  induction b <;> simp_all [realBitGrid,pow_succ,mul_comm]

private lemma realBitGrid_work (b : ℕ) : (realBitGrid b).2=2*b+1 := by
  induction b <;> simp_all [realBitGrid]; omega

noncomputable def countedRealDyadic (b : ℕ) (bits : Fin b → Bool) : ℝ × ℕ :=
  let a := realBitNumerator (List.ofFn bits)
  let d := realBitGrid b
  (a.1/d.1,a.2+d.2+3*b+4)

lemma countedRealDyadic_value (b : ℕ) (bits : Fin b → Bool) :
    (countedRealDyadic b bits).1=(((countedDyadicUniform b bits).1:ℚ):ℝ) := by
  simp [countedRealDyadic,realBitNumerator_value,realBitGrid_value,countedDyadicUniform,
    countedFairBitsIndex_value,gridPoint]

lemma countedRealDyadic_work (b : ℕ) (bits : Fin b → Bool) :
    (countedRealDyadic b bits).2=10*b+6 := by
  simp only [countedRealDyadic,realBitNumerator_work,realBitGrid_work,List.length_ofFn]
  omega

noncomputable def countedRealFairKeySeed (b : ℕ) (s : IndependentKeyFairSeed n b) : IndependentKeySeed n × ℕ :=
  let coins := Vector.ofFn fun i => countedRealDyadic b (s.1 i)
  let keys := Vector.ofFn fun i => countedRealDyadic b (s.2 i)
  ((fun i => (coins.get i).1,fun i => (keys.get i).1),
    (∑ i : Fin n,(coins.get i).2)+(∑ i : Fin n,(keys.get i).2)+6*n+3)

lemma countedRealFairKeySeed_value (b : ℕ) (s : IndependentKeyFairSeed n b) :
    (countedRealFairKeySeed b s).1=independentKeyFairSeedReal b s := by
  simp only [countedRealFairKeySeed,vector_get_ofFn,countedRealDyadic_value,
    independentKeyFairSeedReal,countedIndependentKeyFairSeed,keyMapSeed]

lemma countedRealFairKeySeed_work (b : ℕ) (s : IndependentKeyFairSeed n b) :
    (countedRealFairKeySeed b s).2≤40*(n+1)*(b+1) := by
  simp only [countedRealFairKeySeed,vector_get_ofFn,countedRealDyadic_work,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  nlinarith

lemma realFairCallState_valid (A : Finset (Fin n)) (u z : ℝ) :
    scalarKeyValid (calibrationListState A u z) := by
  refine ⟨calibrationListState_nodup A u z,?_⟩
  have hs : (List.finRange n).Pairwise (·≤·) := by
    rw [← List.ofFn_id]
    exact (show Monotone (fun i : Fin n => i) from monotone_id).sortedLE_ofFn.pairwise
  exact hs.filter _

noncomputable def countedRealFairCall (R b : ℕ) (p : ℝ) (HC : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : CalibrationKeyFairSeed n b R p HC) : ℝ × ℕ :=
  let state := countedPredicateFilter (fun i => i∈A) (List.finRange n)
  let decoded := Vector.ofFn fun j : Fin (confidenceCopyCount p HC) =>
    countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)
  let q := countedScalarKeyQueryAtLevel (calibrationStoredRows y) (state.1,u,z) R p HC
    (fun j => (decoded.get j).1)
  (q.value,q.work+(∑ j : Fin (confidenceCopyCount p HC),(decoded.get j).2)+state.2+6*(n+1)*(m+1)+3)

/-- Equality on every real input and every raw finite-bit seed. -/
lemma countedRealFairCall_value (R b : ℕ) (p : ℝ) (HC : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : CalibrationKeyFairSeed n b R p HC) :
    (countedRealFairCall R b p HC y A u z s).1=calibrationKeyFairCall R b p HC y A u z s := by
  let decoded := fun j => sixSampleTreeMap (independentKeyFairSeedReal b) R (s j)
  have hD : (fun j => (countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).1)=decoded := by
    funext j
    rw [countedSixSampleTreeMap_value]
    exact congrArg (fun f => sixSampleTreeMap f R (s j)) (funext (countedRealFairKeySeed_value b))
  unfold countedRealFairCall
  simp only [vector_get_ofFn,countedPredicateFilter_value]
  rw [hD]
  have hV := countedScalarKeyQueryAtLevel_value (scalarPlannerClampRows (k:=fun _ => m) y)
    (calibrationListState A u z) (realFairCallState_valid A u z) R p HC decoded
  change (countedScalarKeyQueryAtLevel (plannerStoredRows (scalarPlannerClampRows (k:=fun _ => m) y))
    (calibrationListState A u z) R p HC decoded).value=_
  rw [hV,calibrationListState_interpret]
  rfl

def realFairCallWorkBound (n m R b C : ℕ) : ℕ :=
  26*(n+1)*(m+1)+40*(n+1)+C*(100*(scalarKeyPrimitiveBound n m+1)*13^R+3)+10*(C+1)^2+8+
    C*(40*(n+1)*(b+1)+40)*13^R+4*(n+1)

/-- Hard arithmetic work, with no restriction on the observed real values. -/
lemma countedRealFairCall_work (R b : ℕ) (p : ℝ) (HC : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : CalibrationKeyFairSeed n b R p HC) :
    (countedRealFairCall R b p HC y A u z s).2≤realFairCallWorkBound n m R b (confidenceCopyCount p HC) := by
  let rows := calibrationStoredRows y
  let state := calibrationListState A u z
  let decoded := fun j => (countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).1
  have hRows (i : Fin n) : (rows.get i).length≤m := by simp [rows,calibrationStoredRows]
  have hQ := countedScalarKeyQueryAtLevel_work rows m hRows state (realFairCallState_valid A u z) R p HC decoded
  have hD (j : Fin (confidenceCopyCount p HC)) :
      (countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).2≤(40*(n+1)*(b+1)+40)*13^R :=
    (countedSixSampleTreeMap_work _ _ (countedRealFairKeySeed_work b) R (s j)).trans
      (Nat.mul_le_mul_left _ (sixSampleTreeWork_le R (s j)))
  have hSum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hD j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hSum
  have hFilter := countedPredicateFilter_work (fun i => i∈A) (List.finRange n)
  simp only [List.length_finRange] at hFilter
  unfold countedRealFairCall realFairCallWorkBound
  simp only [vector_get_ofFn,countedPredicateFilter_value]
  change (countedScalarKeyQueryAtLevel rows state R p HC decoded).work+
    (∑ j : Fin (confidenceCopyCount p HC),(countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).2)+
      (countedPredicateFilter (fun i => i∈A) (List.finRange n)).2+6*(n+1)*(m+1)+3≤_
  rw [show 26*(n+1)*(m+1)=20*(n+1)*(m+1)+6*(n+1)*(m+1) by ring]
  simp only [Nat.mul_assoc] at hQ hSum ⊢
  omega

noncomputable def countedRealPublicFairCall [NeZero m] (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : PublicCalibrationKeyFairSeed n m h p hh hp) : ℝ × ℕ :=
  countedRealFairCall (keyPublicFairLevel m h) (keyPublicFairPrecision n m h hh) p
    (exists_confidence_level hp.1 hp.2) y A u z s

lemma countedRealPublicFairCall_value [NeZero m] (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : PublicCalibrationKeyFairSeed n m h p hh hp) :
    (countedRealPublicFairCall h p hh hp y A u z s).1=publicCalibrationKeyFairCall h p hh hp y A u z s :=
  countedRealFairCall_value _ _ _ _ y A u z s

end ProphetSecretary.Statistics.Calibration
