import ProphetSecretary.Statistics.Implementation.DiscreteBitInputs
import ProphetSecretary.Statistics.BinaryCalibrationRandomness
import ProphetSecretary.Statistics.PlannerPrimitiveHeight

/-! # Measured binary decoding of discrete-calibration input words -/

open MeasureTheory
open scoped BigOperators

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m J : ℕ} {TSeed PSeed : Type}

def countedBinaryUpwardUniform (b : ℕ) (bits : Fin b → Bool) : BinaryRational × ℕ :=
  let q := countedCanonicalFairWord b bits
  let r := BinaryRational.countedOperation .sub 1 q.1
  (r.1,q.2+r.2+3)

lemma countedBinaryUpwardUniform_value (b : ℕ) (bits : Fin b → Bool) :
    (countedBinaryUpwardUniform b bits).1.value=(countedUpwardDyadicUniform b bits).1 := by
  simp only [countedBinaryUpwardUniform,BinaryRational.countedOperation_value,BinaryRational.applyOperation]
  change (BinaryRational.sub 1 _).value=_
  rw [BinaryRational.sub_value,BinaryRational.one_value,countedCanonicalFairWord_value]
  simp only [countedUpwardDyadicUniform,countedDyadicUniform,countedFairBitsIndex_value]

lemma countedBinaryUpwardUniform_height (b : ℕ) (bits : Fin b → Bool) :
    RationalHeight (countedBinaryUpwardUniform b bits).1.value (b+1) := by
  rw [countedBinaryUpwardUniform_value]
  simp only [countedUpwardDyadicUniform,countedDyadicUniform,countedFairBitsIndex_value]
  simpa only [zero_add] using rationalHeight_one.sub (gridPoint_height b (fairBitsIndex b bits))

lemma countedBinaryUpwardUniform_work (b : ℕ) (bits : Fin b → Bool) :
    (countedBinaryUpwardUniform b bits).2≤3710*(b+2)^3+3 := by
  let q := countedCanonicalFairWord b bits
  have hq := countedCanonicalFairWord_work b bits
  have hOne : RationalHeight (1:BinaryRational).value b := by
    rw [BinaryRational.one_value]
    exact rationalHeight_one.mono (Nat.zero_le b)
  have hr := BinaryRational.countedOperation_work .sub 1 q.1 b hOne (countedCanonicalFairWord_height b bits)
  change q.2+(BinaryRational.countedOperation .sub 1 q.1).2+3≤_
  dsimp only [q] at *
  omega

noncomputable def discreteRankInputReal (v : DiscreteRankInput n m J BinaryRational TSeed PSeed) :
    DiscreteRankInput n m J ℝ TSeed PSeed :=
  (v.1,
    ((fun l => (((v.2.1 l).1.1,fun k => (((v.2.1 l).1.2 k).value:ℝ)),
      ((v.2.1 l).2.1,((v.2.1 l).2.2.value:ℝ)))),
      ((fun k => ((v.2.2.1 k).value:ℝ)),v.2.2.2)))

def countedDecodeDiscreteCalibration (b : ℕ) (v : DiscreteCalibrationBits n m J b TSeed PSeed) :
    DiscreteRankInput n m J BinaryRational TSeed PSeed × ℕ :=
  let rows := Vector.ofFn fun l : Fin m =>
    let clock := countedBinaryRankOrder b (v.2.1 l).1
    let coin := countedBinaryUpwardUniform b (v.2.1 l).2.2
    ((clock.1,(v.2.1 l).2.1,coin.1),clock.2+coin.2+6)
  let online := countedBinaryRankOrder b v.2.2.1
  ((v.1,((fun l => (rows.get l).1),(online.1.2,v.2.2.2))),
    (∑ l : Fin m,(rows.get l).2)+online.2+4*m+10)

private lemma discreteInputGet {A : Type*} {c : ℕ} (f : Fin c → A) (i : Fin c) :
    (Vector.ofFn f).get i=f i := by simp [Vector.get]

lemma binaryValidationClockPair_value (b : ℕ) (v : RankCalibrationClockBits n b) :
    ((countedBinaryRankOrder b v).1.1,(fun k => (((countedBinaryRankOrder b v).1.2 k).value:ℝ)))=
      dyadicValidationGridPair b v := by
  apply Prod.ext
  · rw [countedBinaryRankOrder_permutation,countedRationalValidationOrder_value]
    simp only [dyadicValidationGridPair,validationGridPair,countedDyadicValidationPermutation,countedFairBitsIndex_value]
  · funext k
    have h := congrFun (countedBinaryRankOrder_times b v) k
    rw [congrFun (countedRationalRankClocks_value b v) k] at h
    change (((countedBinaryRankOrder b v).1.2 k).value:ℝ)=(dyadicValidationGridPair b v).2 k
    rw [h]
    simp only [dyadicValidationGridPair,validationGridPair,sortedGridValues,countedDyadicSortedClocks,
      countedFairBitsIndex_value]
    exact gridPoint_ratCast _ _

lemma countedDecodeDiscreteCalibration_value (b : ℕ) (v : DiscreteCalibrationBits n m J b TSeed PSeed) :
    discreteRankInputReal (countedDecodeDiscreteCalibration b v).1=interpretDiscreteCalibrationBits b v := by
  have hPair (l : Fin m) := binaryValidationClockPair_value b (v.2.1 l).1
  have hOnline : (fun k => (((countedBinaryRankOrder b v.2.2.1).1.2 k).value:ℝ))=
      (fun k => ((countedDyadicSortedClocks b v.2.2.1).1 k:ℝ)) := by
    funext k
    have h := congrFun (countedBinaryRankOrder_times b v.2.2.1) k
    rw [congrFun (countedRationalRankClocks_value b v.2.2.1) k] at h
    exact congrArg (fun x : ℚ => (x:ℝ)) h
  simp only [discreteRankInputReal,countedDecodeDiscreteCalibration,discreteInputGet,
    interpretDiscreteCalibrationBits,countedBinaryUpwardUniform_value,hOnline]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext l
      exact congrArg (fun p : Equiv.Perm (Fin n) × (Fin n → ℝ) =>
        (p,(v.2.1 l).2.1,((countedUpwardDyadicUniform b (v.2.1 l).2.2).1:ℝ))) (hPair l)
    · rfl

def discreteInputDecodeWork (n m b : ℕ) : ℕ :=
  m*(binaryRankOrderWorkBound n b+(3710*(b+2)^3+3)+6)+binaryRankOrderWorkBound n b+4*m+10

lemma countedDecodeDiscreteCalibration_work (b : ℕ) (v : DiscreteCalibrationBits n m J b TSeed PSeed) :
    (countedDecodeDiscreteCalibration b v).2≤discreteInputDecodeWork n m b := by
  have hRows := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
    Nat.add_le_add_right (Nat.add_le_add (countedBinaryRankOrder_work b (v.2.1 l).1)
      (countedBinaryUpwardUniform_work b (v.2.1 l).2.2)) 6)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hRows
  have hOnline := countedBinaryRankOrder_work b v.2.2.1
  simp only [countedDecodeDiscreteCalibration,discreteInputGet,discreteInputDecodeWork]
  omega

lemma countedDecodeDiscreteCalibration_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] (b : ℕ) :
    MeasurePreserving (fun v => discreteRankInputReal (countedDecodeDiscreteCalibration (n := n) (m := m) (J := J) b v).1)
      (discreteCalibrationBitsLaw νT νP b) (discreteRankInputLaw νT νP (2^b) (by positivity)) := by
  have h : (fun v : DiscreteCalibrationBits n m J b TSeed PSeed =>
      discreteRankInputReal (countedDecodeDiscreteCalibration b v).1)=interpretDiscreteCalibrationBits b := by
    funext v
    exact countedDecodeDiscreteCalibration_value b v
  rw [h]
  exact interpretDiscreteCalibrationBits_measurePreserving νT νP b

end ProphetSecretary.Statistics.Calibration
