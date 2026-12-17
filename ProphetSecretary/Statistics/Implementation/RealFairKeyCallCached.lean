import ProphetSecretary.Statistics.Implementation.RealFairKeyCall

/-! # Cached real-arithmetic fair-key calls

The executing program takes the supplied depth, dyadic precision and median
half-copy count. It performs no confidence or depth search. The public
schedule appears only in the exact semantic correspondence theorem.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n m : ℕ}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

noncomputable def countedRealScalarKeyAt (rows : Vector (List ℝ) n) (x : ScalarPlannerListState n ℝ)
    (R a : ℕ) (seed : Fin (2*a+1) → SixSampleTree (IndependentKeySeed n) R) : MedianCopiesResult ℝ :=
  let prepared := countedPlannerProbabilities rows
  let frame := countedScalarPlannerFrame (plannerProbabilityRead prepared.1) x
  if frame.1.active.isEmpty then
    ⟨frame.1.emptyValue,prepared.2+frame.2+2,0⟩
  else
    let med := countedMedianCopies a (countedScalarKeySinglePrepared rows (plannerProbabilityRead prepared.1) frame.1.weight x R) seed
    ⟨clipFive med.value,prepared.2+frame.2+med.work+5,med.copies⟩

lemma countedRealScalarKeyAt_value (rows : Vector (List ℝ) n) (x : ScalarPlannerListState n ℝ)
    (R a : ℕ) (p : ℝ) (HC : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (ha : a=(countedConfidenceLevel p HC).1)
    (seed : Fin (2*a+1) → SixSampleTree (IndependentKeySeed n) R) :
    (countedRealScalarKeyAt rows x R a seed).value=
      (countedScalarKeyQueryAtLevel rows x R p HC (fun j => seed (Fin.cast
        (show 2*a+1=confidenceCopyCount p HC by rw [ha]; rfl).symm j))).value := by
  subst a
  unfold countedRealScalarKeyAt countedScalarKeyQueryAtLevel
  dsimp only
  split_ifs
  · rfl
  · rw [countedMedianCopies_value,confidenceMedianCopies_value]
    rfl

lemma countedRealScalarKeyAt_work (rows : Vector (List ℝ) n) (m : ℕ)
    (hRows : ∀ i,(rows.get i).length≤m) (x : ScalarPlannerListState n ℝ) (hx : scalarKeyValid x)
    (R a : ℕ) (seed : Fin (2*a+1) → SixSampleTree (IndependentKeySeed n) R) :
    (countedRealScalarKeyAt rows x R a seed).work≤
      20*(n+1)*(m+1)+40*(n+1)+(2*a+1)*(100*(scalarKeyPrimitiveBound n m+1)*13^R+3)+
        10*(2*a+2)^2+5 := by
  let prep := countedPlannerProbabilities rows
  let frame := countedScalarPlannerFrame (plannerProbabilityRead prep.1) x
  have hp : prep.2≤20*(n+1)*(m+1) := countedPlannerProbabilities_work rows m hRows
  have hf : frame.2≤40*(n+1) := countedScalarPlannerFrame_work (plannerProbabilityRead prep.1) x hx.1
  have hm := countedMedianCopies_work a (countedScalarKeySinglePrepared rows (plannerProbabilityRead prep.1) frame.1.weight x R)
    seed (100*(scalarKeyPrimitiveBound n m+1)*13^R+3)
    (fun s => countedScalarKeySinglePrepared_work rows _ _ m hRows x hx R s)
  have he : 2*a+1+1=2*a+2 := by omega
  simp only [he] at hm
  unfold countedRealScalarKeyAt
  dsimp only
  split_ifs
  · change prep.2+frame.2+2≤_
    omega
  · dsimp only [prep,frame] at hp hf hm ⊢
    omega

noncomputable def countedRealFairCallAt (R b a : ℕ) (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : Fin (2*a+1) → SixSampleTree (IndependentKeyFairSeed n b) R) : ℝ × ℕ :=
  let state := countedPredicateFilter (fun i => i∈A) (List.finRange n)
  let decoded := Vector.ofFn fun j => countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)
  let q := countedRealScalarKeyAt (calibrationStoredRows y) (state.1,u,z) R a (fun j => (decoded.get j).1)
  (q.value,q.work+(∑ j : Fin (2*a+1),(decoded.get j).2)+state.2+6*(n+1)*(m+1)+3)

/-- Cached metadata changes neither the returned number nor the finite
fair-bit random execution. -/
lemma countedRealFairCallAt_value (R b a : ℕ) (p : ℝ) (HC : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (ha : a=(countedConfidenceLevel p HC).1) (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : Fin (2*a+1) → SixSampleTree (IndependentKeyFairSeed n b) R) :
    (countedRealFairCallAt R b a y A u z s).1=calibrationKeyFairCall R b p HC y A u z
      (fun j => s (Fin.cast (show 2*a+1=confidenceCopyCount p HC by rw [ha]; rfl).symm j)) := by
  let decoded := fun j => (countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).1
  have hA := countedRealScalarKeyAt_value (calibrationStoredRows y) (calibrationListState A u z) R a p HC ha decoded
  have hB := countedRealFairCall_value R b p HC y A u z
    (fun j => s (Fin.cast (show 2*a+1=confidenceCopyCount p HC by rw [ha]; rfl).symm j))
  simp only [countedRealFairCall,vector_get_ofFn,countedPredicateFilter_value] at hB
  unfold countedRealFairCallAt
  simp only [vector_get_ofFn,countedPredicateFilter_value]
  exact hA.trans hB

lemma countedRealFairCallAt_work (R b a : ℕ) (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : Fin (2*a+1) → SixSampleTree (IndependentKeyFairSeed n b) R) :
    (countedRealFairCallAt R b a y A u z s).2≤realFairCallWorkBound n m R b (2*a+1) := by
  let rows := calibrationStoredRows y
  let state := calibrationListState A u z
  let decoded := fun j => (countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).1
  have hRows (i : Fin n) : (rows.get i).length≤m := by simp [rows,calibrationStoredRows]
  have hQ := countedRealScalarKeyAt_work rows m hRows state (realFairCallState_valid A u z) R a decoded
  have hD (j : Fin (2*a+1)) :
      (countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).2≤(40*(n+1)*(b+1)+40)*13^R :=
    (countedSixSampleTreeMap_work _ _ (countedRealFairKeySeed_work b) R (s j)).trans
      (Nat.mul_le_mul_left _ (sixSampleTreeWork_le R (s j)))
  have hSum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hD j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hSum
  have hFilter := countedPredicateFilter_work (fun i => i∈A) (List.finRange n)
  simp only [List.length_finRange] at hFilter
  unfold countedRealFairCallAt realFairCallWorkBound
  simp only [vector_get_ofFn,countedPredicateFilter_value]
  change (countedRealScalarKeyAt rows state R a decoded).work+
    (∑ j : Fin (2*a+1),(countedSixSampleTreeMap (countedRealFairKeySeed b) R (s j)).2)+
      (countedPredicateFilter (fun i => i∈A) (List.finRange n)).2+6*(n+1)*(m+1)+3≤_
  rw [show 26*(n+1)*(m+1)=20*(n+1)*(m+1)+6*(n+1)*(m+1) by ring]
  have he : 2*a+1+1=2*a+2 := by omega
  simp only [Nat.mul_assoc,he] at hQ hSum ⊢
  omega

lemma countedRealFairCallAt_draws (R b a : ℕ)
    (s : Fin (2*a+1) → SixSampleTree (IndependentKeyFairSeed n b) R) :
    scalarKeyFairReads b R s≤(2*a+1)*13^R*(2*n*b) := scalarKeyFairReads_le b R s

end ProphetSecretary.Statistics.Calibration
