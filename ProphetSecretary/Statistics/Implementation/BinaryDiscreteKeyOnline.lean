import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyPreparation
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteOnline

/-! # The independent-key binary online rule and its rank-policy semantics -/

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m J : ℕ}

noncomputable def countedBinaryKeyDiscreteDecision (P : FairCallSchedule)
    (prep : BinaryDiscretePreparation n m J) (t x : BinaryRational)
    (H : RankHistory n) (i : Fin n) (r : PolicyQueryArray n J (P.KeySeed n)) : Bool×ℕ :=
  countedBinaryDiscreteDecision (countedBinaryDiscreteKeyCall P) prep t x H i r

lemma countedBinaryKeyDiscreteDecision_value [NeZero m] (T P : FairCallSchedule) (lo hi : BinaryRational)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (r : DiscreteRankInput n m J BinaryRational (T.KeySeed n) (P.KeySeed n))
    (x : BinaryRational) (H : RankHistory n) (k i : Fin n) :
    (countedBinaryKeyDiscreteDecision P (countedBinaryKeyDiscretePrepare T P lo hi y r)
      (r.2.2.1 k) x H i r.2.2.2).1=
    (rankDiscreteSamplePolicy (lo.value:ℝ) (hi.value:ℝ)
      (fun q z seed => realDiscreteKeyCall T q Finset.univ 1 z seed) (realDiscreteKeyCall P)).decide
      ((fun i l => ((y i l).value:ℝ)),discreteRankInputReal r) k i (x.value:ℝ) H := by
  let prep := countedBinaryKeyDiscretePrepare T P lo hi y r
  let q := reservoirCoordinates.symm (trainingAndValidation (fun i l => ((y i l).value:ℝ))).1
  let estimateR := fun (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (seed : P.KeySeed n) =>
    (realDiscreteKeyCall P q A u z seed,0)
  have hPrep := countedBinaryKeyDiscretePrepare_value T P lo hi y r
  have hActive := countedBinaryDiscretePreparation_active lo hi
    (fun (a : Fin n → Fin m → BinaryRational) (z : BinaryRational) (seed : T.KeySeed n) =>
      countedBinaryDiscreteKeyCall T a Finset.univ 1 z seed)
    (countedBinaryDiscreteKeyCall (n:=n) (m:=m) P) (discreteFirstBlock y) r.1
    (fun l => ((r.2.1 l).1.1,discreteValidationBlock y l,(r.2.1 l).1.2,(r.2.1 l).2.1))
    (fun l => (r.2.1 l).2.2)
  have hCoeff : ∀ l,((binaryDiscreteCoefficient prep.coefficients l).value:ℝ)=
      familyCoefficient (lo.value:ℝ) (hi.value:ℝ) J l := by
    intro l
    rw [show prep.coefficients=(countedBinaryDiscreteCoefficients J lo hi).1 from rfl,
      countedBinaryDiscreteCoefficients_value]
    simpa only [storedCalibrationCoefficient_value] using
      storedCalibrationCoefficient_ratCast J lo.value hi.value l
  have h := countedBinaryDiscreteDecision_real_value (countedBinaryDiscreteKeyCall P)
    (countedRationalDiscreteKeyCall P) (countedBinaryDiscreteKeyCall_value P)
    estimateR (countedRationalDiscreteKeyCall_real_value P) prep hActive
    (lo.value:ℝ) (hi.value:ℝ) q hPrep.1 hCoeff (r.2.2.1 k) x
    (fun j => ((r.2.2.1 j).value:ℝ)) k i rfl H r.2.2.2
  have hj := congrArg (fun j => (preparedDiscretePolicy (lo.value:ℝ) (hi.value:ℝ)
    (realDiscreteKeyCall P) (q,j)).clockToRank.decide
      ((fun l => ((r.2.2.1 l).value:ℝ)),r.2.2.2) k i (x.value:ℝ) H) hPrep.2
  exact h.trans hj

lemma countedBinaryKeyDiscreteDecision_work (P : FairCallSchedule)
    (prep : BinaryDiscretePreparation n m J) (t x : BinaryRational)
    (H : RankHistory n) (i : Fin n) (r : PolicyQueryArray n J (P.KeySeed n))
    (Y M B : ℕ) (hB : 2≤B) (hm : m≤2^M) (hY : ∀ i l,RationalHeight (prep.rows i l).value Y)
    (ht : RationalHeight t.value B) (hx : RationalHeight x.value B)
    (hz : ∀ l,RationalHeight (binaryDiscreteCoefficient prep.coefficients l).value B) :
    (countedBinaryKeyDiscreteDecision P prep t x H i r).2≤
      binaryCalibrationOnlineWork n J B
        (binaryKeyQueryValueHeight n m Y M (7*(B+1)) B P.bits P.level)
        (binaryDiscreteKeyCallWork P n m Y M (7*(B+1)) B) := by
  apply countedBinaryDiscreteDecision_work _ _ _ _ _ _ _ _ _ _ ht hx (hz _)
  intro l _
  have hU : RationalHeight (binaryRemainingHorizon t).evaluate.1.value (7*(B+1)) := by
    rw [CalibrationBinaryExpr.evaluate_value]
    exact (binaryRemainingHorizon t).value_height B (binaryRemainingHorizon_leaves _ _ ht)
  exact ⟨countedBinaryDiscreteKeyCall_height P _ _ _ _ _ Y M _ B hm hY hU (hz l) hB,
      countedBinaryDiscreteKeyCall_work P _ _ _ _ _ Y M _ B hm hY hU (hz l) hB⟩

end ProphetSecretary.Statistics.Calibration
