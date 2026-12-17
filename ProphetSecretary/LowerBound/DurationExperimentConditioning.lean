import ProphetSecretary.LowerBound.DurationGuaranteeTransfer
import ProphetSecretary.Model.LearnerConditioning

/-!
# Conditioning the hidden-duration experiment on actual training data

Frozen policies use exactly their sampling transcripts and independent
seeds. Fubini identifies their average excess with the learner's actual
payoff under each fixed sign. Responses are differentiated only after
the training data and resulting policy are fixed.
-/

open MeasureTheory Set Filter
namespace ProphetSecretary.LowerBound.Experiment
open ProphetSecretary.Model

lemma measurable_frozenDurationExcess (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) (θ : ℝ) :
    Measurable (fun d : Reservoir (E.size j) k × L.Seed =>
      E.durationExcess j (L.frozenRandomizedPolicy d.1 d.2) θ) :=
  (L.measurable_frozenExpectedDuration (E.law j θ)).sub_const optimalCompetitiveRatio

lemma integrable_frozenDurationExcess (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) (θ : ℝ)
    (D : Measure (Reservoir (E.size j) k × L.Seed)) [IsProbabilityMeasure D] :
    Integrable (fun d => E.durationExcess j (L.frozenRandomizedPolicy d.1 d.2) θ) D :=
  (L.integrable_frozenExpectedDuration (E.law j θ) D).sub (integrable_const _)

lemma measurable_frozenDurationResponse (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) {C ρ : ℝ} (hρ : 0<ρ)
    (hTaylor : ∀ (π : RandomizedPolicy (E.size j)) θ,θ∈Icc (0:ℝ) ρ →
      |E.durationExcess j π θ-E.durationExcess j π 0-θ*deriv (E.durationExcess j π) 0|≤C*θ^2) :
    Measurable (fun d : Reservoir (E.size j) k × L.Seed =>
      deriv (E.durationExcess j (L.frozenRandomizedPolicy d.1 d.2)) 0) := by
  apply ProphetSecretary.Analysis.measurable_linearResponse
    (fun θ d => E.durationExcess j (L.frozenRandomizedPolicy d.1 d.2) θ) _ hρ
  · intro θ _
    exact E.measurable_frozenDurationExcess j L θ
  · intro d θ hθ
    exact hTaylor _ θ hθ

lemma scalarRegret_mem_interval (E : Experiment) (j : ℕ) (π : RandomizedPolicy (E.size j))
    {H : ℝ} (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂(E.law j 0).law i,x≤H)
    (hw : E.weight j∈Icc (0:ℝ) 1) : E.scalarRegret j π∈Icc (0:ℝ) (H+1) := by
  have hP := (E.law j 0).integrable_maximum_of_bounded hcap
  have hc : 0≤1-E.weight j := by linarith only [hw.2]
  have hOpt := scalarObjective_le_optimal π (E.law j 0) hP hw.1 hc
  have hJ := π.scalarObjective_nonnegative (E.law j 0) hP hw.1 hc
  have hV := optimalScalarValue_le_benchmark (E.law j 0) hP hw.1 hc
  have hM := (E.law j 0).expectedMaximum_le_of_bounded hH hcap
  have hWM := mul_le_mul_of_nonneg_left hM hw.1
  have hWH := mul_le_mul_of_nonneg_right hw.2 hH
  unfold scalarRegret
  constructor <;> linarith only [hOpt,hJ,hV,hWM,hWH,hw.1]

lemma measurable_frozenScalarRegret (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) (hP : Integrable Instance.maximum (E.law j 0).valuesLaw) :
    Measurable (fun d : Reservoir (E.size j) k × L.Seed => E.scalarRegret j (L.frozenRandomizedPolicy d.1 d.2)) :=
  measurable_const.sub (L.measurable_frozenScalarObjective (E.law j 0) hP measurable_const measurable_const)

lemma integrable_frozenScalarRegret (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) {H : ℝ} (hH : 0≤H)
    (hcap : ∀ i,∀ᵐ x ∂(E.law j 0).law i,x≤H) (hw : E.weight j∈Icc (0:ℝ) 1)
    (D : Measure (Reservoir (E.size j) k × L.Seed)) [IsProbabilityMeasure D] :
    Integrable (fun d => E.scalarRegret j (L.frozenRandomizedPolicy d.1 d.2)) D := by
  apply Integrable.of_bound
    (E.measurable_frozenScalarRegret j L ((E.law j 0).integrable_maximum_of_bounded hcap)).aestronglyMeasurable (H+1)
  exact Eventually.of_forall (fun d => by
    have h := E.scalarRegret_mem_interval j (L.frozenRandomizedPolicy d.1 d.2) hH hcap hw
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)

lemma integrable_frozenDurationShiftedExcess (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) (θ v : ℝ)
    (hP : Integrable Instance.maximum (E.law j θ).valuesLaw)
    (D : Measure (Reservoir (E.size j) k × L.Seed)) [IsProbabilityMeasure D] :
    Integrable (fun d => E.durationShiftedExcess j (L.frozenRandomizedPolicy d.1 d.2) θ v) D :=
  (L.integrable_frozenScalarObjective (E.law j θ) hP D (E.weight j) (1-E.weight j-v)).sub (integrable_const _)

/-- The current-law training expectation equals the implemented
learner's current-law payoff, with no differentiation of that learner. -/
theorem integral_actualDurationShiftedExcess (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) (θ v : ℝ)
    (hP : Integrable Instance.maximum (E.law j θ).valuesLaw) :
    (∫ d,E.durationShiftedExcess j (L.frozenRandomizedPolicy d.1 d.2) θ v
      ∂((E.law j θ).reservoirLaw k).prod L.seedLaw)=E.trainedDurationShiftedExcess j L θ v := by
  unfold durationShiftedExcess trainedDurationShiftedExcess
  rw [integral_sub (L.integrable_frozenScalarObjective (E.law j θ) hP _ (E.weight j) (1-E.weight j-v))
      (integrable_const _),L.integral_frozenScalarObjective (E.law j θ) hP _ (E.weight j) (1-E.weight j-v)]
  simp only [integral_const,probReal_univ,one_smul]
  rfl

end ProphetSecretary.LowerBound.Experiment
