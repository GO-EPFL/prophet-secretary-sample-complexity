import ProphetSecretary.Statistics.DiscreteConditioning

/-! # Fresh-policy statistics as functions of prepared data -/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} {PSeed : Type} [MeasurableSpace PSeed]

noncomputable def preparedDiscreteRandomizedPolicy
    (νP : Measure PSeed) [IsProbabilityMeasure νP] (lo hi : ℝ)
    (C : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (a : DiscretePreparation n m J) : RandomizedPolicy n :=
  RandomizedPolicy.ofRule (policyQueryArrayLaw νP) (preparedDiscretePolicy lo hi C a)
    (preparedDiscretePolicy_isMeasurable lo hi C hC a)

private noncomputable def preparationJointRule (lo hi : ℝ) (C : ContinuationEstimator n m PSeed) :
    Policy (DiscretePreparation n m J × PolicyQueryArray n J PSeed) n where
  decide p t i x H := (preparedDiscretePolicy lo hi C p.1).decide p.2 t i x H

private lemma preparationJointRule_isMeasurable (lo hi : ℝ) (C : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    (preparationJointRule (J:=J) lo hi C).IsMeasurable := by
  let Ω := (DiscretePreparation n m J × PolicyQueryArray n J PSeed) × (ℝ × (Fin n × (ℝ × History n)))
  let E := (Reservoir n m × PolicyQueryArray n J PSeed) × (ℝ × (Fin n × (ℝ × History n)))
  have hEval : Measurable (fun p : Fin (J+1) × E =>
      (discreteFamilyPolicy lo hi C p.1).decide p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
    measurable_from_prod_countable_right (fun j => discreteFamilyPolicy_isMeasurable lo hi C hC j)
  exact hEval.comp (show Measurable (fun p : Ω => (p.1.1.2,((p.1.1.1,p.1.2),p.2))) by fun_prop)

lemma measurable_preparedDiscreteReward (P : Instance n)
    (νP : Measure PSeed) [IsProbabilityMeasure νP] (lo hi : ℝ)
    (C : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Measurable (fun a : DiscretePreparation n m J => (preparedDiscreteRandomizedPolicy νP lo hi C hC a).expectedReward P) := by
  let N := policyQueryArrayLaw (n:=n) (J:=J) νP
  let Ω := DiscretePreparation n m J × World n (PolicyQueryArray n J PSeed)
  have hf : Measurable (fun p : Ω =>
      (preparationJointRule lo hi C).reward (p.1,p.2.2.2) Finset.univ p.2.1 p.2.2.1) :=
    Policy.measurable_reward _ (preparationJointRule_isMeasurable lo hi C hC)
      (by fun_prop) (fun i => by fun_prop) (fun i => by fun_prop) Finset.univ
  have hm := (hf.stronglyMeasurable.integral_prod_right' (ν:=P.worldLaw N)).measurable
  convert hm using 1
  funext a
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω =>
    (Policy.outcomes_eq_of_actions_eq _ _ (a,ω.2.2) ω.2.2 Finset.univ ω.1 ω.2.1 (fun _ => rfl)).1.symm)

lemma measurable_preparedDiscreteReach (P : Instance n)
    (νP : Measure PSeed) [IsProbabilityMeasure νP] (lo hi : ℝ)
    (C : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) (i : Fin n) :
    Measurable (fun a : DiscretePreparation n m J =>
      (preparedDiscretePolicy lo hi C a).reachProbability P (policyQueryArrayLaw νP) i) := by
  let N := policyQueryArrayLaw (n:=n) (J:=J) νP
  let Ω := DiscretePreparation n m J × World n (PolicyQueryArray n J PSeed)
  have hf : Measurable (fun p : Ω =>
      (preparationJointRule lo hi C).reachIndicator (p.1,p.2.2.2) p.2.1 p.2.2.1 i) :=
    Policy.measurable_reachIndicator _ (preparationJointRule_isMeasurable lo hi C hC)
      (by fun_prop) (fun j => by fun_prop) (fun j => by fun_prop) i
  have hm := (hf.stronglyMeasurable.integral_prod_right' (ν:=P.worldLaw N)).measurable
  convert hm using 1
  funext a
  rw [Policy.reachProbability_eq_integral_indicator _ (preparedDiscretePolicy_isMeasurable lo hi C hC a)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  have h := (Policy.outcomes_eq_of_actions_eq (preparationJointRule lo hi C) (preparedDiscretePolicy lo hi C a)
    (a,ω.2.2) ω.2.2 Finset.univ ω.1 ω.2.1 (fun _ => rfl)).2
  simp only [Policy.reachIndicator,Policy.Reaches,h]
  rfl

end ProphetSecretary.Statistics.Calibration
