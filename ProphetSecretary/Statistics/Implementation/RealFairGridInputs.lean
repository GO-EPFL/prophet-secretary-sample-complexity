import ProphetSecretary.Statistics.Implementation.RealFairKeyCall
import ProphetSecretary.Statistics.Implementation.DiscreteBitInputs

/-! # Real-arithmetic decoding of the finite-grid input law

Each clock word gives both its sortable integer key and its numerical real
value. The permutation and ordered timestamps retain their joint law,
including the deterministic identity order at ties.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

noncomputable def countedRealClockPair (b : ℕ) (bits : RankCalibrationClockBits n b) :
    (Equiv.Perm (Fin n) × (Fin n → ℝ)) × ℕ :=
  let grid := countedRankClockGrid b bits
  let ordered := countedValidationKeyPermutation grid.1.get
  let p := vectorPermutation ordered.1
  let times := Vector.ofFn fun k => countedRealDyadic b (bits (p k))
  ((p,fun k => (times.get k).1),grid.2+5*ordered.2+(∑ k : Fin n,(times.get k).2)+8*(n+1)^2+3)

def realClockPairWork (n b : ℕ) : ℕ := rankClockGridWork n b+28*(n+1)^2+n*(10*b+6)+3

lemma countedRealClockPair_work (b : ℕ) (bits : RankCalibrationClockBits n b) :
    (countedRealClockPair b bits).2≤realClockPairWork n b := by
  have hOrder := countedValidationKeyPermutation_work (countedRankClockGrid b bits).1.get
  unfold countedRealClockPair realClockPairWork
  simp only [countedRankClockGrid_work,vector_get_ofFn,countedRealDyadic_work,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

lemma countedRealClockPair_value (b : ℕ) (bits : RankCalibrationClockBits n b) :
    (countedRealClockPair b bits).1=dyadicValidationGridPair b bits := by
  have hGrid : (countedRankClockGrid b bits).1.get=fun i => fairBitsIndex b (bits i) := by
    rw [countedRankClockGrid_value]
    funext i
    exact countedFairBitsIndex_value b (bits i)
  unfold countedRealClockPair dyadicValidationGridPair validationGridPair
  simp only [hGrid,vectorPermutation_eq,vector_get_ofFn]
  apply Prod.ext
  · rfl
  · funext k
    let v := fun i => fairBitsIndex b (bits i)
    let p := (countedValidationKeyPermutation v).1
    have hSort := countedSortVector_eq_of_sorted_permutation v p (countedValidationKeyPermutation_monotone v)
    change (countedRealDyadic b (bits (p k))).1=gridPoint (2^b) ((countedSortVector v).1 k)
    rw [hSort,countedRealDyadic_value]
    simp only [Function.comp_apply,countedDyadicUniform,countedFairBitsIndex_value]
    exact gridPoint_ratCast _ _

lemma countedRealClockPair_online_value (b : ℕ) (bits : RankCalibrationClockBits n b) :
    (countedRealClockPair b bits).1.2=fun k => (((countedDyadicSortedClocks b bits).1 k:ℚ):ℝ) := by
  rw [countedRealClockPair_value]
  funext k
  simp only [dyadicValidationGridPair,validationGridPair,sortedGridValues,countedDyadicSortedClocks,
    countedFairBitsIndex_value]
  exact (gridPoint_ratCast _ _).symm

noncomputable def countedRealUpwardCoin (b : ℕ) (bits : Fin b → Bool) : ℝ × ℕ :=
  let q := countedRealDyadic b bits
  (1-q.1,q.2+3)

lemma countedRealUpwardCoin_value (b : ℕ) (bits : Fin b → Bool) :
    (countedRealUpwardCoin b bits).1=(((countedUpwardDyadicUniform b bits).1:ℚ):ℝ) := by
  simp only [countedRealUpwardCoin,countedRealDyadic_value,countedUpwardDyadicUniform,Rat.cast_sub,Rat.cast_one]

lemma countedRealUpwardCoin_work (b : ℕ) (bits : Fin b → Bool) :
    (countedRealUpwardCoin b bits).2=10*b+9 := by
  simp only [countedRealUpwardCoin,countedRealDyadic_work]

noncomputable def countedRealDiscreteInputs (b : ℕ) (v : DiscreteCalibrationBits n m J b TSeed PSeed) :
    DiscreteRankInput n m J ℝ TSeed PSeed × ℕ :=
  let val := Vector.ofFn fun l : Fin m =>
    let clock := countedRealClockPair b (v.2.1 l).1
    let coin := countedRealUpwardCoin b (v.2.1 l).2.2
    ((clock.1,(v.2.1 l).2.1,coin.1),clock.2+coin.2+6)
  let online := countedRealClockPair b v.2.2.1
  ((v.1,((fun l => (val.get l).1),(online.1.2,v.2.2.2))),
    (∑ l : Fin m,(val.get l).2)+online.2+4*m+10)

def realDiscreteInputsWork (n m b : ℕ) : ℕ :=
  m*(realClockPairWork n b+(10*b+9)+6)+realClockPairWork n b+4*m+10

lemma countedRealDiscreteInputs_work (b : ℕ) (v : DiscreteCalibrationBits n m J b TSeed PSeed) :
    (countedRealDiscreteInputs b v).2≤realDiscreteInputsWork n m b := by
  have hRows := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
    Nat.add_le_add_right (Nat.add_le_add (countedRealClockPair_work b (v.2.1 l).1)
      (countedRealUpwardCoin_work b (v.2.1 l).2.2).le) 6)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hRows
  have hOnline := countedRealClockPair_work b v.2.2.1
  simp only [countedRealDiscreteInputs,vector_get_ofFn,realDiscreteInputsWork]
  omega

lemma countedRealDiscreteInputs_value (b : ℕ) (v : DiscreteCalibrationBits n m J b TSeed PSeed) :
    (countedRealDiscreteInputs b v).1=interpretDiscreteCalibrationBits b v := by
  simp only [countedRealDiscreteInputs,vector_get_ofFn]
  rw [countedRealClockPair_online_value]
  simp only [interpretDiscreteCalibrationBits,countedRealClockPair_value,countedRealUpwardCoin_value]

lemma countedRealDiscreteInputs_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] (b : ℕ) :
    MeasurePreserving (fun v => (countedRealDiscreteInputs (n:=n) (m:=m) (J:=J) b v).1)
      (discreteCalibrationBitsLaw νT νP b) (discreteRankInputLaw νT νP (2^b) (by positivity)) := by
  have h : (fun v : DiscreteCalibrationBits n m J b TSeed PSeed => (countedRealDiscreteInputs b v).1)=
      interpretDiscreteCalibrationBits b := funext (countedRealDiscreteInputs_value b)
  rw [h]
  exact interpretDiscreteCalibrationBits_measurePreserving νT νP b

end ProphetSecretary.Statistics.Calibration
