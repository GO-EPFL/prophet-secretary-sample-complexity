import ProphetSecretary.Statistics.SharedPilotLearner
import ProphetSecretary.Statistics.RankCalibratedLearner
import ProphetSecretary.Model.RankLearnerToClock
import ProphetSecretary.Model.RankValueTransform
import ProphetSecretary.Model.RankSeedTransport
import ProphetSecretary.Statistics.SharedPilotFairMarks

/-! # The shared-pilot transformation commutes with rank observation -/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model
variable {n m : ℕ}

private noncomputable def positiveRankRule : RankPolicy Unit n where
  decide _ _ _ x _ := if 0<x then true else false

private lemma positiveRankRule_measurable : (positiveRankRule (n:=n)).IsMeasurable := by
  change Measurable (fun p : Unit × (Fin n × (Fin n × (ℝ × RankHistory n))) =>
    if 0<p.2.2.2.1 then true else false)
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const

noncomputable def rankPolicy (hm : 1≤m) (L : RankLearner n (2*m)) : RankPolicy (Input m L.rankToClock) n where
  decide p k i x H := if scaleAt hm L.rankToClock p=0 then
    ((positiveRankRule (n:=n)).pullbackValuesBy (fun _ => ()) (retainedObservation hm L.rankToClock)).decide p k i x H
  else (L.policy.pullbackValuesBy (fun p => (innerTraining hm L.rankToClock p,innerSeed L.rankToClock p))
    (displayedObservation hm L.rankToClock)).decide p k i x H

lemma rankPolicy_isMeasurable (hm : 1≤m) (L : RankLearner n (2*m)) :
    (rankPolicy hm L).IsMeasurable := by
  have hPos := (positiveRankRule (n:=n)).pullbackValuesBy_isMeasurable positiveRankRule_measurable
    (fun _ : Input m L.rankToClock => ()) measurable_const
    (retainedObservation hm L.rankToClock) (measurable_retainedObservation hm L.rankToClock)
  have hs : Measurable (innerSeed L.rankToClock) := by
    exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hBound := L.policy.pullbackValuesBy_isMeasurable L.policy_isMeasurable
    (fun p => (innerTraining hm L.rankToClock p,innerSeed L.rankToClock p))
    ((measurable_innerTraining hm L.rankToClock).prodMk hs)
    (displayedObservation hm L.rankToClock) (measurable_displayedObservation hm L.rankToClock)
  exact hPos.ite (measurableSet_eq_fun ((measurable_scaleAt hm L.rankToClock).comp measurable_fst) measurable_const) hBound

/-- The equality holds on every raw history, since value maps preserve
presence and labels even when the displayed value is zero. -/
lemma rankPolicy_rankToClock (hm : 1≤m) (L : RankLearner n (2*m)) :
    (rankPolicy hm L).rankToClock=policy hm L.rankToClock := by
  apply congrArg Policy.mk
  funext p t i x H
  by_cases h : scaleAt hm L.rankToClock p=0
  · simp only [rankPolicy,h,if_true,positiveRankRule,
      RankPolicy.pullbackValuesBy,Policy.pullbackValuesBy,firstPositiveRule]
  · simp only [rankPolicy,RankPolicy.rankToClock,h,if_false,
      RankPolicy.pullbackValuesBy,Policy.pullbackValuesBy,RankLearner.rankToClock_policy,
      currentRankFromClock_mapValues,rankHistoryFromClock_mapValues]
    rfl

noncomputable def rankLearner (hm : 1≤m) (L : RankLearner n (2*m)) : RankLearner n (sampleBudget m) :=
  RankLearner.ofComputedSamplePolicy (Seed m L.rankToClock) (seedLaw m L.rankToClock)
    (rankPolicy hm L) (rankPolicy_isMeasurable hm L)

lemma rankLearner_policy_decide (hm : 1≤m) (L : RankLearner n (2*m))
    (p : Input m L.rankToClock) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    (rankLearner hm L).policy.decide p k i x H=(rankPolicy hm L).decide p k i x H :=
  RankLearner.ofComputedSamplePolicy_decide _ _ _ _ p.1 p.2 k i x H

lemma rankLearner_rankToClock_policy (hm : 1≤m) (L : RankLearner n (2*m)) :
    (rankLearner hm L).rankToClock.policy=(learner hm L.rankToClock).policy := by
  apply congrArg Policy.mk
  funext p t i x H
  exact (rankLearner_policy_decide hm L p (currentRankFromClock i H) i x (rankHistoryFromClock i H)).trans
    ((congrArg (fun π : Policy (Input m L.rankToClock) n => π.decide p t i x H)
      (rankPolicy_rankToClock hm L)).trans (learner_decide hm L.rankToClock p t i x H).symm)

lemma rankLearner_expectedReward (hm : 1≤m) (L : RankLearner n (2*m)) (P : Instance n) :
    (rankLearner hm L).expectedReward P=(learner hm L.rankToClock).expectedReward P := by
  rw [←RankLearner.rankToClock_expectedReward, Learner.expectedReward, Learner.expectedReward]
  change (∫ ω,(rankLearner hm L).rankToClock.policy.reward ω.2.2 Finset.univ ω.1 ω.2.1
    ∂P.worldLaw ((P.reservoirLaw (sampleBudget m)).prod (seedLaw m L.rankToClock)))=_
  rw [rankLearner_rankToClock_policy]
  rfl

noncomputable def markedRankPolicy {E : Type} (hm : 1≤m) (L : RankLearner n (2*m))
    (decode : E → MarkArray n m ℝ) : RankPolicy (Reservoir n (sampleBudget m) × (E × L.Seed)) n :=
  (rankPolicy hm L).pullbackSeed (fun p =>
    (p.1,seedFromMarks L.rankToClock (unpackMarks (decode p.2.1)) p.2.2))

lemma markedRankPolicy_isMeasurable {E : Type} [MeasurableSpace E]
    (hm : 1≤m) (L : RankLearner n (2*m)) (decode : E → MarkArray n m ℝ) (hd : Measurable decode) :
    (markedRankPolicy hm L decode).IsMeasurable := by
  have hp := (seedFromMarks_measurePreserving L.rankToClock).measurable
  have hu := (unpackMarks_measurePreserving n m).measurable.comp hd
  exact (rankPolicy hm L).pullbackSeed_measurable (rankPolicy_isMeasurable hm L)
    (measurable_fst.prodMk (hp.comp ((hu.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))))

lemma markedRankPolicy_rankToClock {E : Type} (hm : 1≤m) (L : RankLearner n (2*m))
    (decode : E → MarkArray n m ℝ) :
    (markedRankPolicy hm L decode).rankToClock=markPolicy hm L.rankToClock decode := by
  let f := fun p : Reservoir n (sampleBudget m) × (E × L.Seed) =>
    (p.1,seedFromMarks L.rankToClock (unpackMarks (decode p.2.1)) p.2.2)
  have h : (markedRankPolicy hm L decode).rankToClock=((rankPolicy hm L).rankToClock).pullbackSeed f := rfl
  rw [h,rankPolicy_rankToClock]
  rfl

noncomputable def markedRankLearner {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hm : 1≤m) (L : RankLearner n (2*m)) (decode : E → MarkArray n m ℝ) (hd : Measurable decode) :
    RankLearner n (sampleBudget m) :=
  RankLearner.ofComputedSamplePolicy (E × L.Seed) (ν.prod L.seedLaw)
    (markedRankPolicy hm L decode) (markedRankPolicy_isMeasurable hm L decode hd)

lemma markedRankLearner_policy_decide {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hm : 1≤m) (L : RankLearner n (2*m)) (decode : E → MarkArray n m ℝ) (hd : Measurable decode)
    (p : Reservoir n (sampleBudget m) × (E × L.Seed)) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    (markedRankLearner ν hm L decode hd).policy.decide p k i x H=(markedRankPolicy hm L decode).decide p k i x H :=
  RankLearner.ofComputedSamplePolicy_decide _ _ _ _ p.1 p.2 k i x H

lemma markedRankLearner_rankToClock_policy {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hm : 1≤m) (L : RankLearner n (2*m)) (decode : E → MarkArray n m ℝ) (hd : Measurable decode) :
    (markedRankLearner ν hm L decode hd).rankToClock.policy=(markedLearner ν hm L.rankToClock decode hd).policy := by
  apply congrArg Policy.mk
  funext p t i x H
  exact (markedRankLearner_policy_decide ν hm L decode hd p (currentRankFromClock i H) i x (rankHistoryFromClock i H)).trans
    ((congrArg (fun π : Policy (Reservoir n (sampleBudget m) × (E × L.Seed)) n => π.decide p t i x H)
      (markedRankPolicy_rankToClock hm L decode)).trans
        (markedLearner_decide ν hm L.rankToClock decode hd p.1 p.2.1 p.2.2 t i x H).symm)

lemma markedRankLearner_expectedReward {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hm : 1≤m) (L : RankLearner n (2*m)) (decode : E → MarkArray n m ℝ) (hd : Measurable decode) (P : Instance n) :
    (markedRankLearner ν hm L decode hd).expectedReward P=(markedLearner ν hm L.rankToClock decode hd).expectedReward P := by
  rw [←RankLearner.rankToClock_expectedReward,Learner.expectedReward,Learner.expectedReward]
  change (∫ ω,(markedRankLearner ν hm L decode hd).rankToClock.policy.reward ω.2.2 Finset.univ ω.1 ω.2.1
    ∂P.worldLaw ((P.reservoirLaw (sampleBudget m)).prod (ν.prod L.seedLaw)))=_
  rw [markedRankLearner_rankToClock_policy]
  rfl

noncomputable def fairMarkRankLearner (hm : 1≤m) (L : RankLearner n (2*m)) (b : ℕ) :
    RankLearner n (sampleBudget m) :=
  markedRankLearner (Measure.pi (fun _ : Fin (markSlots n m) => ProphetSecretary.Probability.fairBitVectorLaw b))
    hm L (fairMarkDecoder b) (measurable_of_countable _)

lemma fairMarkRankLearner_expectedReward (hm : 1≤m) (L : RankLearner n (2*m)) (b : ℕ) (P : Instance n) :
    (fairMarkRankLearner hm L b).expectedReward P=(fairMarkLearner hm L.rankToClock b).expectedReward P :=
  markedRankLearner_expectedReward _ hm L (fairMarkDecoder b) (measurable_of_countable _) P

end ProphetSecretary.Statistics.SharedPilot
