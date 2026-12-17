import ProphetSecretary.FixedHorizon.ValidationMoments
import ProphetSecretary.Model.PolicySeedTransport
import ProphetSecretary.Model.UniformPolicyMixture

/-! # Conditioning on validation and the first sample block -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

def reward (P : Instance n) (ν : Measure S) (F : Family n m J S)
    (q : Reservoir n m) (j : Fin (J+1)) : ℝ :=
  ∫ ω : World n S, (F j).reward (q,ω.2.2) Finset.univ ω.1 ω.2.1 ∂P.worldLaw ν

def reach (P : Instance n) (ν : Measure S) (F : Family n m J S)
    (q : Reservoir n m) (j : Fin (J+1)) (i : Fin n) : ℝ :=
  ∫ ω : World n S, (F j).reachIndicator (q,ω.2.2) ω.1 ω.2.1 i ∂P.worldLaw ν

def policyAt (ν : Measure S) [IsProbabilityMeasure ν] (F : Family n m J S)
    (hF : ∀ j, (F j).IsMeasurable) (q : Reservoir n m) (j : Fin (J+1)) : RandomizedPolicy n :=
  RandomizedPolicy.ofRule ν ((F j).pullbackSeed (Prod.mk q))
    ((F j).pullbackSeed_measurable (hF j) (measurable_const.prodMk measurable_id))

lemma reward_eq (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν] (F : Family n m J S)
    (hF : ∀ j,(F j).IsMeasurable) (q : Reservoir n m) (j : Fin (J+1)) :
    reward P ν F q j = (policyAt ν F hF q j).expectedReward P := rfl

lemma duration_policy_eq (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν] (F : Family n m J S)
    (hF : ∀ j,(F j).IsMeasurable) (q : Reservoir n m) (j : Fin (J+1)) :
    duration P ν F q j = (policyAt ν F hF q j).expectedDuration P :=
  duration_eq P ν F q j

lemma reach_eq (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν] (F : Family n m J S)
    (hF : ∀ j,(F j).IsMeasurable) (q : Reservoir n m) (j : Fin (J+1)) (i : Fin n) :
    reach P ν F q j i = (policyAt ν F hF q j).rule.reachProbability P ν i :=
  ((policyAt ν F hF q j).rule.reachProbability_eq_integral_indicator
    (policyAt ν F hF q j).measurable_rule P (policyAt ν F hF q j).seedLaw i).symm

lemma reward_measurable (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Family n m J S) (hF : ∀ j,(F j).IsMeasurable) :
    Measurable (fun p : Reservoir n m × Fin (J+1) => reward P ν F p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro j
  let A := Reservoir n m × World n S
  have h : Measurable (fun p : A => (F j).reward (p.1,p.2.2.2) Finset.univ p.2.1 p.2.2.1) :=
    (F j).measurable_reward (hF j) (by fun_prop) (fun _ => by fun_prop)
      (fun _ => by fun_prop) Finset.univ
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw ν)).measurable

lemma duration_measurable (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Family n m J S) (hF : ∀ j,(F j).IsMeasurable) :
    Measurable (fun p : Reservoir n m × Fin (J+1) => duration P ν F p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro j
  have h : Measurable (fun p : Reservoir n m × World n S => times F p.1 p.2 j) :=
    measurable_times F hF measurable_fst measurable_snd j
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw ν)).measurable

lemma reach_measurable (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Family n m J S) (hF : ∀ j,(F j).IsMeasurable) (i : Fin n) :
    Measurable (fun p : Reservoir n m × Fin (J+1) => reach P ν F p.1 p.2 i) := by
  apply measurable_from_prod_countable_left
  intro j
  let A := Reservoir n m × World n S
  have h : Measurable (fun p : A => (F j).reachIndicator (p.1,p.2.2.2) p.2.1 p.2.2.1 i) :=
    (F j).measurable_reachIndicator (hF j) (by fun_prop) (fun _ => by fun_prop)
      (fun _ => by fun_prop) i
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw ν)).measurable

section
variable (P : Instance n) (νT : Measure T) (ν : Measure S) [IsProbabilityMeasure νT]
  [IsProbabilityMeasure ν] (F : Family n m J S) (target : Reservoir n m × T → ℝ)
  (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target)
include hF ht

theorem reward_integrable (hP : Integrable Instance.maximum P.valuesLaw) :
    Integrable (fun w => reward P ν F w.1 (selected F target w)) (law P νT ν m) := by
  have h := (reward_measurable P ν F hF).comp
    (measurable_fst.prodMk (measurable_selected F target hF ht))
  apply Integrable.of_bound h.aestronglyMeasurable P.expectedMaximum
  filter_upwards with w
  let π := policyAt ν F hF w.1 (selected F target w)
  change ‖π.expectedReward P‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (π.expectedReward_nonnegative P)]
  exact π.expectedReward_le_maximum P hP

theorem duration_integrable :
    Integrable (fun w => duration P ν F w.1 (selected F target w)) (law P νT ν m) := by
  have h := (duration_measurable P ν F hF).comp
    (measurable_fst.prodMk (measurable_selected F target hF ht))
  apply Integrable.of_bound h.aestronglyMeasurable 1
  filter_upwards with w
  change ‖duration P ν F w.1 (selected F target w)‖ ≤ _
  rw [duration_policy_eq P ν F hF,Real.norm_eq_abs,
    abs_of_nonneg (RandomizedPolicy.expectedDuration_nonnegative _ _)]
  exact RandomizedPolicy.expectedDuration_le_one _ _

theorem reach_integrable (i : Fin n) :
    Integrable (fun w => reach P ν F w.1 (selected F target w) i) (law P νT ν m) := by
  have h := (reach_measurable P ν F hF i).comp
    (measurable_fst.prodMk (measurable_selected F target hF ht))
  apply Integrable.of_bound h.aestronglyMeasurable 1
  filter_upwards with w
  change ‖reach P ν F w.1 (selected F target w) i‖ ≤ _
  rw [reach_eq P ν F hF,Policy.reachProbability,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one (μ:=P.worldLaw ν)

end

end

end ProphetSecretary.FixedHorizon.Validation
