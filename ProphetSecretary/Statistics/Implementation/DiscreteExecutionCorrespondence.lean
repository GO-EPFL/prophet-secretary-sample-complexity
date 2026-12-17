import ProphetSecretary.Statistics.DiscreteRationalInputLaw
import ProphetSecretary.Statistics.Implementation.DiscreteExecutionParameters
import ProphetSecretary.Statistics.DiscreteFairGlobalUpper

/-!
# Public discrete execution and the statistical learner

The rational public parameters specialize to the actual finite-bit rank
learner. Seed transport below preserves the complete auxiliary law and
individual decisions, including histories containing zero-valued offers.
-/

set_option synthInstance.maxSize 512

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model
variable {n m : ℕ}

lemma measurable_realDiscreteKeyCall (s : FairCallSchedule) :
    Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × s.KeySeed n))) =>
      realDiscreteKeyCall s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  measurable_calibrationKeyFairCall s.level s.bits (s.failure:ℝ) s.realConfidence

lemma measurable_realDiscreteTargetCall (s : FairCallSchedule) :
    Measurable (fun p : Reservoir n m × (ℝ × s.KeySeed n) =>
      realDiscreteKeyCall s p.1 Finset.univ 1 p.2.1 p.2.2) :=
  measurable_calibrationKeyFairTargetCall s.level s.bits (s.failure:ℝ) s.realConfidence

private noncomputable def publicGridRankLearner (n m J : ℕ) [NeZero m] (lo hi : ℝ) (b : ℕ)
    (hT pT hP pP : Ioo (0:ℝ) 1) : RankLearner n (2*m) :=
  discreteRankLearnerCore (J:=J) lo hi
    (discreteRankInputLaw
      (discreteFairSeedLaw n m hT pT hT.property pT.property)
      (discreteFairSeedLaw n m hP pP hP.property pP.property) (2^b) (by positivity))
    (discreteFairTargetCall hT pT hT.property pT.property)
    (publicCalibrationKeyFairCall hP pP hP.property pP.property)
    (measurable_discreteFairTargetCall _ _ _ _) (measurable_publicCalibrationKeyFairCall _ _ _ _)

noncomputable def executionRankLearner (x : DiscreteExecutionParameters) : RankLearner x.n (2*x.m) :=
  discreteRankLearnerCore (J:=x.grid) x.lo (1/4)
    (discreteRankInputLaw (n:=x.n) (m:=x.m) (J:=x.grid) (x.targetSchedule.keyLaw x.n) (x.policySchedule.keyLaw x.n)
      (2^x.clockBits) (by positivity))
    (fun q z s => realDiscreteKeyCall x.targetSchedule q Finset.univ 1 z s)
    (realDiscreteKeyCall x.policySchedule)
    (measurable_realDiscreteTargetCall _) (measurable_realDiscreteKeyCall _)

private lemma executionRankLearner_eq_public (x : DiscreteExecutionParameters) :
    executionRankLearner x=publicGridRankLearner x.n x.m x.grid x.lo (1/4) x.clockBits
      ⟨(x.targetAccuracy:ℝ),x.targetAccuracy_mem⟩ ⟨(x.targetFailure:ℝ),x.targetFailure_mem⟩
      ⟨(x.policyAccuracy:ℝ),x.policyAccuracy_mem⟩ ⟨(x.policyFailure:ℝ),x.policyFailure_mem⟩ := rfl

noncomputable def executionFairCore (x : DiscreteExecutionParameters) : RankLearner x.n (2*x.m) :=
  fairDiscreteRankLearnerCore x.n x.m x.grid x.lo x.lo_mem.1 x.lo_mem.2.le x.grid_pos x.two_le

/-- The executable public callbacks and their complete seed laws are the
same as those of the learner used in the bounded statistical theorem. -/
theorem executionRankLearner_eq_fairCore (x : DiscreteExecutionParameters) :
    executionRankLearner x=executionFairCore x := by
  let tH : Ioo (0:ℝ) 1 := ⟨1/(x.m:ℝ),inverseSampleAccuracy_mem x.m x.two_le⟩
  let tP : Ioo (0:ℝ) 1 := ⟨discreteTargetFailureBudget x.m x.grid,
    discreteTargetFailureBudget_mem x.m x.grid (NeZero.pos x.m) x.grid_pos⟩
  let pH : Ioo (0:ℝ) 1 := ⟨discretePolicyAccuracy x.m x.lo,
    discretePolicyAccuracy_mem x.m (NeZero.pos x.m) x.lo_mem.1 x.lo_mem.2.le⟩
  let pP : Ioo (0:ℝ) 1 := ⟨discretePolicyFailureBound x.n x.m x.grid,
    discretePolicyFailureBudget_mem x.n x.m x.grid x.positive_n (NeZero.pos x.m) x.grid_pos⟩
  have eT : (⟨(x.targetAccuracy:ℝ),x.targetAccuracy_mem⟩ : Ioo (0:ℝ) 1)=tH :=
    Subtype.ext x.targetAccuracy_cast
  have eTP : (⟨(x.targetFailure:ℝ),x.targetFailure_mem⟩ : Ioo (0:ℝ) 1)=tP :=
    Subtype.ext x.targetFailure_cast
  have eP : (⟨(x.policyAccuracy:ℝ),x.policyAccuracy_mem⟩ : Ioo (0:ℝ) 1)=pH :=
    Subtype.ext x.policyAccuracy_cast
  have ePP : (⟨(x.policyFailure:ℝ),x.policyFailure_mem⟩ : Ioo (0:ℝ) 1)=pP :=
    Subtype.ext x.policyFailure_cast
  calc
    executionRankLearner x=publicGridRankLearner x.n x.m x.grid x.lo (1/4) x.clockBits
      ⟨(x.targetAccuracy:ℝ),x.targetAccuracy_mem⟩ ⟨(x.targetFailure:ℝ),x.targetFailure_mem⟩
      ⟨(x.policyAccuracy:ℝ),x.policyAccuracy_mem⟩ ⟨(x.policyFailure:ℝ),x.policyFailure_mem⟩ :=
        executionRankLearner_eq_public x
    _ = publicGridRankLearner x.n x.m x.grid x.lo (1/4) x.clockBits tH tP pH pP := by rw [eT,eTP,eP,ePP]
    _ = executionFairCore x := rfl

lemma executionCoefficient_eq_boundedFloor (x : DiscreteExecutionParameters) :
    x.lo=discreteLowerCoefficient ProphetSecretary.Statistics.SharedPilot.boundedMeanFloor := by
  norm_num [DiscreteExecutionParameters.lo,DiscreteExecutionParameters.loRat,discreteLowerCoefficient,
    discreteBoundarySlack,ProphetSecretary.Statistics.SharedPilot.boundedMeanFloor]

private lemma fairCore_congr {n m J J' : ℕ} [NeZero n] [NeZero m] {lo lo' : ℝ}
    (eJ : J=J') (elo : lo=lo') (hlo : 0<lo) (hlo' : 0<lo') (hhi : lo≤1/4) (hhi' : lo'≤1/4)
    (hJ : 0<J) (hJ' : 0<J') (hm : 2≤m) :
    fairDiscreteRankLearnerCore n m J lo hlo hhi hJ hm=
      fairDiscreteRankLearnerCore n m J' lo' hlo' hhi' hJ' hm := by
  cases eJ
  cases elo
  rfl

/-- The rank execution implements the fixed bounded learner appearing in
the shared-pilot reduction after rank-to-clock transport. -/
theorem executionRankLearner_rankToClock_eq (x : DiscreteExecutionParameters) :
    (executionRankLearner x).rankToClock=ProphetSecretary.Statistics.SharedPilot.boundedFairLearner x.n x.m := by
  rw [executionRankLearner_eq_fairCore]
  unfold ProphetSecretary.Statistics.SharedPilot.boundedFairLearner fairDiscreteClockLearner
  rw [dif_pos (show 2≤x.m ∧ 0<x.n from ⟨x.two_le,x.positive_n⟩)]
  apply congrArg RankLearner.rankToClock
  apply fairCore_congr
  · unfold DiscreteExecutionParameters.grid
    rw [executionCoefficient_eq_boundedFloor]
  · exact executionCoefficient_eq_boundedFloor x

def rankLearnerSeedCast {n k : ℕ} {L L' : RankLearner n k} (e : L=L') : L.Seed→L'.Seed :=
  cast (congrArg RankLearner.Seed e)

lemma rankLearnerSeedCast_measurePreserving {n k : ℕ} {L L' : RankLearner n k} (e : L=L') :
    MeasurePreserving (rankLearnerSeedCast e) L.seedLaw L'.seedLaw := by
  cases e
  exact MeasurePreserving.id _

lemma rankLearnerSeedCast_decide {n k : ℕ} {L L' : RankLearner n k} (e : L=L')
    (y : Reservoir n k) (s : L.Seed) (rank identity : Fin n) (offer : ℝ) (H : RankHistory n) :
    L.policy.decide (y,s) rank identity offer H=
      L'.policy.decide (y,rankLearnerSeedCast e s) rank identity offer H := by
  cases e
  rfl

noncomputable def executionSeedToFairCore (x : DiscreteExecutionParameters) :
    (executionRankLearner x).Seed→(executionFairCore x).Seed :=
  rankLearnerSeedCast (executionRankLearner_eq_fairCore x)

lemma executionSeedToFairCore_measurePreserving (x : DiscreteExecutionParameters) :
    MeasurePreserving (executionSeedToFairCore x) (executionRankLearner x).seedLaw (executionFairCore x).seedLaw :=
  rankLearnerSeedCast_measurePreserving (executionRankLearner_eq_fairCore x)

lemma executionRankLearner_decide (x : DiscreteExecutionParameters)
    (y : Reservoir x.n (2*x.m)) (s : (executionRankLearner x).Seed)
    (rank identity : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    (executionRankLearner x).policy.decide (y,s) rank identity offer H=
      (rankDiscreteSamplePolicy (J:=x.grid) x.lo (1/4)
        (fun q z seed => realDiscreteKeyCall x.targetSchedule q Finset.univ 1 z seed)
        (realDiscreteKeyCall x.policySchedule)).decide (y,s) rank identity offer H :=
by
  have hN : 0<(2^x.clockBits:ℕ) := pow_pos (by decide) _
  haveI : IsProbabilityMeasure (discreteRankInputLaw (n:=x.n) (m:=x.m) (J:=x.grid)
      (x.targetSchedule.keyLaw x.n) (x.policySchedule.keyLaw x.n) (2^x.clockBits) hN) := by
    unfold discreteRankInputLaw FairCallSchedule.keyLaw
    infer_instance
  exact RankLearner.ofComputedSamplePolicy_decide
    (DiscreteRankInput x.n x.m x.grid ℝ (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (discreteRankInputLaw (n:=x.n) (m:=x.m) (J:=x.grid) (x.targetSchedule.keyLaw x.n) (x.policySchedule.keyLaw x.n) (2^x.clockBits) hN)
    (rankDiscreteSamplePolicy (J:=x.grid) x.lo (1/4)
      (fun q z seed => realDiscreteKeyCall x.targetSchedule q Finset.univ 1 z seed)
      (realDiscreteKeyCall x.policySchedule))
    (rankDiscreteSamplePolicy_isMeasurable _ _ _ _ (measurable_realDiscreteTargetCall _)
      (measurable_realDiscreteKeyCall _)) y s rank identity offer H

/-- Pointwise agreement includes every encoded training outcome and every
possible causal observation history; no law-specific premise is used. -/
theorem countedBinaryDiscreteLearnerDecision_eq_fairCore (x : DiscreteExecutionParameters)
    (y : Fin x.n→Fin (2*x.m)→BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (rank identity : Fin x.n) (offer : BinaryRational) (H : RankHistory x.n) :
    (countedBinaryDiscreteLearnerDecision x.policySchedule
      (countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
        (BinaryRational.ofRat (1/4)) x.clockBits y bits) rank identity offer H).1=
      (executionFairCore x).policy.decide
        ((fun i l => ((y i l).value:ℝ)),executionSeedToFairCore x (interpretDiscreteCalibrationBits x.clockBits bits))
        rank identity (offer.value:ℝ) H := by
  have h := countedBinaryDiscreteLearnerDecision_value x.targetSchedule x.policySchedule
    (BinaryRational.ofRat x.loRat) (BinaryRational.ofRat (1/4)) x.clockBits y bits rank identity offer H
  rw [BinaryRational.ofRat_value,BinaryRational.ofRat_value] at h
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
  have hAction := executionRankLearner_decide x
    (fun i l => ((y i l).value:ℝ)) (interpretDiscreteCalibrationBits x.clockBits bits) rank identity (offer.value:ℝ) H
  exact h.trans (hAction.symm.trans
    (rankLearnerSeedCast_decide (executionRankLearner_eq_fairCore x) _ _ _ _ _ _))

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open MeasureTheory ProphetSecretary.Analysis ProphetSecretary.Model ProphetSecretary.Probability

/-- The actual complete finite-bit array has the auxiliary law of the
statistical rank learner after the parameter interpretation. -/
theorem executionInterpretBits_measurePreserving (x : DiscreteExecutionParameters) :
    MeasurePreserving
      (fun bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
        (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n) =>
        executionSeedToFairCore x (interpretDiscreteCalibrationBits x.clockBits bits))
      (discreteCalibrationBitsLaw (x.targetSchedule.keyLaw x.n) (x.policySchedule.keyLaw x.n) x.clockBits)
      (executionFairCore x).seedLaw :=
  (executionSeedToFairCore_measurePreserving x).comp
    (interpretDiscreteCalibrationBits_measurePreserving (x.targetSchedule.keyLaw x.n) (x.policySchedule.keyLaw x.n) x.clockBits)

theorem executionRankLearner_expectedReward_eq (x : DiscreteExecutionParameters) (P : Instance x.n) :
    (executionRankLearner x).expectedReward P=
      (ProphetSecretary.Statistics.SharedPilot.boundedFairLearner x.n x.m).expectedReward P := by
  rw [←executionRankLearner_rankToClock_eq x]
  exact ((executionRankLearner x).rankToClock_expectedReward P).symm

theorem executionRankLearner_reachProbability_eq (x : DiscreteExecutionParameters) (P : Instance x.n) (i : Fin x.n) :
    (executionRankLearner x).reachProbability P i=
      (ProphetSecretary.Statistics.SharedPilot.boundedFairLearner x.n x.m).reachProbability P i := by
  rw [←executionRankLearner_rankToClock_eq x]
  exact ((executionRankLearner x).rankToClock_reachProbability P i).symm

end ProphetSecretary.Statistics.Calibration
