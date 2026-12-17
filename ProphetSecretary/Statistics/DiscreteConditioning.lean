import ProphetSecretary.Statistics.DiscretePreparedPolicy
import ProphetSecretary.Model.UniformPolicyMixture
import Mathlib.Probability.HasLaw

/-!
# Reward, duration and reach after fixing offline data

Fubini on the actual regrouped world law identifies the learner's outcomes
with averages of the independently executed prepared policies.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]

section Conditioning

variable (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
  [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
  (zlo zhi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed)
  (policyEstimate : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
  (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))

local notation "D" => DiscreteOfflineData n m J TSeed PSeed
local notation "S" => PolicyQueryArray n J PSeed
local notation "O" => discreteOfflineDataLaw (m := m) (J := J) P νT νP
local notation "N" => policyQueryArrayLaw (n := n) (J := J) νP
local notation "A" => discreteOfflinePrepare (J := J) zlo zhi targetEstimate policyEstimate

/-- The randomized policy deployed after conditioning on the offline data. -/
noncomputable def conditionalDiscretePolicy (d : D) : RandomizedPolicy n :=
  RandomizedPolicy.ofRule N (preparedDiscretePolicy zlo zhi policyEstimate (A d))
    (preparedDiscretePolicy_isMeasurable zlo zhi policyEstimate hC (A d))

noncomputable def discreteOfflineOnlineRule : Policy (D × S) n where
  decide p t i x H := (preparedDiscretePolicy zlo zhi policyEstimate (A p.1)).decide p.2 t i x H

include hT hC in
lemma discreteOfflineOnlineRule_isMeasurable : (discreteOfflineOnlineRule (J := J) zlo zhi targetEstimate policyEstimate).IsMeasurable := by
  let Ω := (D × S) × (ℝ × (Fin n × (ℝ × History n)))
  let E := (Reservoir n m × PolicyQueryArray n J PSeed) × (ℝ × (Fin n × (ℝ × History n)))
  have hA : Measurable (fun p : Ω => A p.1.1) :=
    (measurable_discreteOfflinePrepare zlo zhi targetEstimate policyEstimate hT hC).comp
      (measurable_fst.comp measurable_fst)
  have hEval : Measurable (fun p : Fin (J+1) × E =>
      (discreteFamilyPolicy zlo zhi policyEstimate p.1).decide p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
    measurable_from_prod_countable_right (fun j => discreteFamilyPolicy_isMeasurable zlo zhi policyEstimate hC j)
  have hInput : Measurable (fun p : Ω => ((A p.1.1).2,(((A p.1.1).1,p.1.2),p.2))) :=
    (measurable_snd.comp hA).prodMk (((measurable_fst.comp hA).prodMk (by fun_prop)).prodMk measurable_snd)
  have h := hEval.comp hInput
  simpa only [Policy.IsMeasurable,discreteOfflineOnlineRule,preparedDiscretePolicy,Function.comp_def] using h

noncomputable def discreteOfflineOnlinePolicy : RandomizedPolicy n :=
  RandomizedPolicy.ofRule ((O).prod N) (discreteOfflineOnlineRule zlo zhi targetEstimate policyEstimate)
    (discreteOfflineOnlineRule_isMeasurable (J := J) zlo zhi targetEstimate policyEstimate hT hC)

def mergeDiscreteWorld (p : D × World n S) : World n (D × S) :=
  (p.2.1,p.2.2.1,p.1,p.2.2.2)

omit [NeZero m] in
lemma mergeDiscreteWorld_measurePreserving :
    MeasurePreserving (mergeDiscreteWorld (n := n) (m := m) (J := J) (TSeed := TSeed) (PSeed := PSeed))
      ((O).prod (P.worldLaw N)) (P.worldLaw ((O).prod N)) := by
  let X := P.valuesLaw
  let U := Instance.clocksLaw n
  have h1 := (MeasurePreserving.id O).prod ((measurePreserving_prodAssoc X U N).symm MeasurableEquiv.prodAssoc)
  have h2 := (measurePreserving_prodAssoc O (X.prod U) N).symm MeasurableEquiv.prodAssoc
  have h3 := (Measure.measurePreserving_swap (μ := O) (ν := X.prod U)).prod (MeasurePreserving.id N)
  have h4 := measurePreserving_prodAssoc (X.prod U) O N
  have h5 := measurePreserving_prodAssoc X U ((O).prod N)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

noncomputable def mergeDiscreteWorldEquiv : (D × World n S) ≃ᵐ World n (D × S) where
  toFun := mergeDiscreteWorld
  invFun ω := (ω.2.2.1,ω.1,ω.2.1,ω.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : D × World n S => (p.2.1,p.2.2.1,p.1,p.2.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun ω : World n (D × S) => (ω.2.2.1,ω.1,ω.2.1,ω.2.2.2))
    fun_prop

def splitDiscreteWorld (ω : World n (Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed)) : D × World n S :=
  ((splitDiscreteOfflineOnline ω.2.2).1,ω.1,ω.2.1,(splitDiscreteOfflineOnline ω.2.2).2)

omit [NeZero m] in
lemma splitDiscreteWorld_measurePreserving :
    MeasurePreserving (splitDiscreteWorld (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed))
      (P.worldLaw ((P.reservoirLaw (2*m)).prod (discreteCalibratedSeedLaw νT νP)))
      ((O).prod (P.worldLaw N)) := by
  have hSeed := (MeasurePreserving.id P.valuesLaw).prod
    ((MeasurePreserving.id (Instance.clocksLaw n)).prod
      (splitDiscreteOfflineOnline_measurePreserving (m:=m) (J:=J) P νT νP))
  exact ((mergeDiscreteWorld_measurePreserving (m:=m) (J:=J) P νT νP).symm
    (mergeDiscreteWorldEquiv (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed))).comp hSeed

local notation "Q" => discreteOfflineOnlinePolicy (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC
local notation "C" => conditionalDiscretePolicy (J := J) νP zlo zhi targetEstimate policyEstimate hC
local notation "L" => discreteLearnerCore (J := J) zlo zhi νT νP targetEstimate policyEstimate hT hC

private lemma conditional_outcomes (p : D × World n S) :
    (Q).realizedReward (mergeDiscreteWorld p)=(C p.1).realizedReward p.2 ∧
    (Q).realizedDuration (mergeDiscreteWorld p)=(C p.1).realizedDuration p.2 := by
  apply Policy.outcomes_eq_of_actions_eq
  intro i
  rfl

private lemma learner_outcomes (ω : World n (Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed)) :
    ((L).randomizedPolicy P).realizedReward ω=(Q).realizedReward (mergeDiscreteWorld (splitDiscreteWorld ω)) ∧
    ((L).randomizedPolicy P).realizedDuration ω=(Q).realizedDuration (mergeDiscreteWorld (splitDiscreteWorld ω)) := by
  apply Policy.outcomes_eq_of_actions_eq
  intro i
  change (L).policy.decide ω.2.2 _ i _ _ = (discreteSamplePolicy zlo zhi targetEstimate policyEstimate).decide ω.2.2 _ i _ _
  exact Learner.ofComputedSamplePolicy_decide _ _ _ _ _ _ _ _ _ _

theorem discreteLearnerCore_expectedReward_eq_integral (hP : Integrable Instance.maximum P.valuesLaw) :
    (L).expectedReward P = ∫ d, (C d).expectedReward P ∂O := by
  have hMerge := mergeDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hSplit := splitDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hI := hMerge.integrable_comp_of_integrable ((Q).integrable_realizedReward P hP)
  have hMap := hSplit.hasLaw.integral_comp hI.aestronglyMeasurable
  calc
    _ = ∫ ω, ((Q).realizedReward ∘ mergeDiscreteWorld ∘ splitDiscreteWorld) ω
        ∂P.worldLaw ((P.reservoirLaw (2*m)).prod (L).seedLaw) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (learner_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC ω).1)
    _ = ∫ p, ((Q).realizedReward ∘ mergeDiscreteWorld) p ∂(O).prod (P.worldLaw N) := hMap
    _ = (∫ d, ∫ ω, ((Q).realizedReward ∘ mergeDiscreteWorld) (d,ω) ∂P.worldLaw N ∂O) := integral_prod _ hI
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun d => integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (conditional_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC (d,ω)).1)

theorem discreteLearnerCore_meanDuration_eq_integral :
    (L).meanDuration P = ∫ d, (C d).expectedDuration P ∂O := by
  have hMerge := mergeDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hSplit := splitDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hI := hMerge.integrable_comp_of_integrable ((Q).integrable_realizedDuration P)
  have hMap := hSplit.hasLaw.integral_comp hI.aestronglyMeasurable
  calc
    _ = ∫ ω, ((Q).realizedDuration ∘ mergeDiscreteWorld ∘ splitDiscreteWorld) ω
        ∂P.worldLaw ((P.reservoirLaw (2*m)).prod (L).seedLaw) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (learner_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC ω).2)
    _ = ∫ p, ((Q).realizedDuration ∘ mergeDiscreteWorld) p ∂(O).prod (P.worldLaw N) := hMap
    _ = (∫ d, ∫ ω, ((Q).realizedDuration ∘ mergeDiscreteWorld) (d,ω) ∂P.worldLaw N ∂O) := integral_prod _ hI
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun d => integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (conditional_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC (d,ω)).2)

private lemma integrable_conditioned_reach (i : Fin n) :
    Integrable (fun ω : (Q).World => (Q).rule.reachIndicator ω.2.2 ω.1 ω.2.1 i)
      (P.worldLaw (Q).seedLaw) := by
  have hm := (Q).rule.measurable_reachIndicator (Q).measurable_rule
    (measurable_snd.comp measurable_snd)
    (fun j => (measurable_pi_apply j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) i
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun ω => by
    have h := (Q).rule.reachIndicator_mem_unit ω.2.2 ω.1 ω.2.1 i
    change ‖(Q).rule.reachIndicator ω.2.2 ω.1 ω.2.1 i‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

theorem discreteLearnerCore_reachProbability_eq_integral (i : Fin n) :
    (L).reachProbability P i = ∫ d, (C d).rule.reachProbability P N i ∂O := by
  let f := fun ω : (Q).World => (Q).rule.reachIndicator ω.2.2 ω.1 ω.2.1 i
  have hMerge := mergeDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hSplit := splitDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hI := hMerge.integrable_comp_of_integrable
    (integrable_conditioned_reach (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC i)
  have hMap := hSplit.hasLaw.integral_comp hI.aestronglyMeasurable
  calc
    _ = ∫ ω, (f ∘ mergeDiscreteWorld ∘ splitDiscreteWorld) ω
        ∂P.worldLaw ((P.reservoirLaw (2*m)).prod (L).seedLaw) := by
      rw [Learner.reachProbability,(L).policy.reachProbability_eq_integral_indicator (L).policy_isMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        have h := (learner_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC ω).2
        change (L).policy.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 =
          (Q).rule.stoppingTime ((splitDiscreteOfflineOnline ω.2.2).1,(splitDiscreteOfflineOnline ω.2.2).2) Finset.univ ω.1 ω.2.1 at h
        simp only [f,Policy.reachIndicator,Policy.Reaches,Function.comp_def,mergeDiscreteWorld,splitDiscreteWorld]
        simp only [h]
        split_ifs <;> rfl
    _ = ∫ p, (f ∘ mergeDiscreteWorld) p ∂(O).prod (P.worldLaw N) := hMap
    _ = (∫ d, ∫ ω, (f ∘ mergeDiscreteWorld) (d,ω) ∂P.worldLaw N ∂O) := integral_prod _ hI
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun d => by
        refine (integral_congr_ae (Filter.Eventually.of_forall (fun ω : World n S => ?_))).trans
          ((C d).rule.reachProbability_eq_integral_indicator (C d).measurable_rule P N i).symm
        have h := (conditional_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC (d,ω)).2
        change (Q).rule.stoppingTime (d,ω.2.2) Finset.univ ω.1 ω.2.1 =
          (C d).rule.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 at h
        simp only [f,Policy.reachIndicator,Policy.Reaches,Function.comp_def,mergeDiscreteWorld,h]
        split_ifs <;> rfl

include hT in
theorem integrable_conditionalDiscreteReward (hP : Integrable Instance.maximum P.valuesLaw) :
    Integrable (fun d => (C d).expectedReward P) O := by
  have hM := mergeDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hI := (hM.integrable_comp_of_integrable ((Q).integrable_realizedReward P hP)).integral_prod_left
  apply hI.congr
  exact Filter.Eventually.of_forall fun d => integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    (conditional_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC (d,ω)).1)

include hT in
theorem integrable_conditionalDiscreteDuration :
    Integrable (fun d => (C d).expectedDuration P) O := by
  have hM := mergeDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hI := (hM.integrable_comp_of_integrable ((Q).integrable_realizedDuration P)).integral_prod_left
  apply hI.congr
  exact Filter.Eventually.of_forall fun d => integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    (conditional_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC (d,ω)).2)

include hT in
theorem integrable_conditionalDiscreteReach (i : Fin n) :
    Integrable (fun d => (C d).rule.reachProbability P N i) O := by
  have hM := mergeDiscreteWorld_measurePreserving (m := m) (J := J) P νT νP
  have hI := (hM.integrable_comp_of_integrable
    (integrable_conditioned_reach (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC i)).integral_prod_left
  apply hI.congr
  exact Filter.Eventually.of_forall fun d => by
    refine (integral_congr_ae (Filter.Eventually.of_forall (fun ω : World n S => ?_))).trans
      ((C d).rule.reachProbability_eq_integral_indicator (C d).measurable_rule P N i).symm
    have h := (conditional_outcomes (J := J) P νT νP zlo zhi targetEstimate policyEstimate hT hC (d,ω)).2
    change (Q).rule.stoppingTime (d,ω.2.2) Finset.univ ω.1 ω.2.1 =
      (C d).rule.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 at h
    simp only [Policy.reachIndicator,Policy.Reaches,Function.comp_def,mergeDiscreteWorld,h]
    split_ifs <;> rfl

end Conditioning

end ProphetSecretary.Statistics.Calibration
