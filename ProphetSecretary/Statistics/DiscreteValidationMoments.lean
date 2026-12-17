import ProphetSecretary.Statistics.DiscreteValidationLaw
import ProphetSecretary.Probability.UniformQuantileCalibration

/-!
# Moments of the actual categorical calibration error

The auxiliary points generated from independent validation profiles
have the iid uniform law. Their ceiling-rank order statistic therefore
has mean error at most `1/(m+1)` and mean-square error at most `2/m`.
The target is fixed before the independent validation block.
-/

open MeasureTheory Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Probability
variable {Y : Type*} [MeasurableSpace Y] {J m : ℕ}

noncomputable def discreteValidationError (μ : Measure Y) (t : Y → Fin (J+1) → ℝ)
    (hm : 0<m) (ρ : ℝ) (hρ : ρ∈Ioc (0:ℝ) 1)
    (z : Fin m → (Y × ℝ) × ℝ) : ℝ :=
  uniformQuantile m (validationQuantileRank m ρ)
    (validationQuantileRank_bounds hm hρ).1 (validationQuantileRank_bounds hm hρ).2
    (fun i => validationAuxiliaryPoint μ t (z i))-ρ

lemma measurable_discreteValidationError (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hm : 0<m) (ρ : ℝ) (hρ : ρ∈Ioc (0:ℝ) 1) :
    Measurable (discreteValidationError μ t hm ρ hρ) :=
  ((measurable_uniformQuantile m _ _ _).comp
    (validationAuxiliaryPoints_measurePreserving μ t ht m).measurable).sub_const ρ

/-- `eq:calibration-moments`, on the actual validation-profile,
comparison-coin and auxiliary-tag product law. -/
theorem discreteValidationError_moments (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hm : 0<m) (ρ : ℝ) (hρ : ρ∈Ioc (0:ℝ) 1) :
    let D := Measure.pi (fun _ : Fin m => (μ.prod Model.Instance.uniformClock).prod Model.Instance.uniformClock)
    |∫ z,discreteValidationError μ t hm ρ hρ z ∂D|≤1/((m:ℝ)+1) ∧
      (∫ z,(discreteValidationError μ t hm ρ hρ z)^2 ∂D)≤2/(m:ℝ) := by
  let r := validationQuantileRank m ρ
  have hr := validationQuantileRank_bounds hm hρ
  have hl : (m:ℝ)*ρ≤r := Nat.le_ceil _
  have hu : (r:ℝ)≤(m:ℝ)*ρ+1 :=
    (Nat.ceil_lt_add_one (show 0≤(m:ℝ)*ρ from mul_nonneg (Nat.cast_nonneg _) hρ.1.le)).le
  have hMom := uniformQuantile_calibration_moments m r hr.1 hr.2 ⟨hρ.1.le,hρ.2⟩ hl hu
  have hMP := validationAuxiliaryPoints_measurePreserving μ t ht m
  have hf : Measurable (fun a => uniformQuantile m r hr.1 hr.2 a-ρ) :=
    (measurable_uniformQuantile m r hr.1 hr.2).sub_const ρ
  have he := hMP.hasLaw.integral_comp hf.aestronglyMeasurable
  have he2 := hMP.hasLaw.integral_comp (hf.pow_const 2).aestronglyMeasurable
  change (∫ z,discreteValidationError μ t hm ρ hρ z ∂Measure.pi
    (fun _ : Fin m => (μ.prod Model.Instance.uniformClock).prod Model.Instance.uniformClock))=_ at he
  change (∫ z,(discreteValidationError μ t hm ρ hρ z)^2 ∂Measure.pi
    (fun _ : Fin m => (μ.prod Model.Instance.uniformClock).prod Model.Instance.uniformClock))=_ at he2
  dsimp only
  rw [he,he2]
  exact hMom

end ProphetSecretary.Statistics.Calibration
