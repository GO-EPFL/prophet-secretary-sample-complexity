import ProphetSecretary.Model.DurationStability

/-!
# Mean duration differences controlled by scalar regret

Absolute differences of means are bounded by the mean absolute
difference on the common online trajectory. The outcome-stability
bound then gives a squared mean-duration bound uniform over policies.
-/

open MeasureTheory
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma RandomizedPolicy.abs_expectedDuration_difference_le (π ρ : RandomizedPolicy n) (P : Instance n) :
    |π.expectedDuration P-ρ.expectedDuration P|≤π.expectedDurationDifference ρ P := by
  let μ := π.pairWorldLaw ρ P
  let T := fun ω => π.realizedDuration (π.pairWorldLeft ρ ω)
  let U := fun ω => ρ.realizedDuration (π.pairWorldRight ρ ω)
  have hT : Integrable T μ := (π.pairWorldLeft_measurePreserving ρ P).integrable_comp_of_integrable (π.integrable_realizedDuration P)
  have hU : Integrable U μ := (π.pairWorldRight_measurePreserving ρ P).integrable_comp_of_integrable (ρ.integrable_realizedDuration P)
  have heT : (∫ ω,T ω ∂μ)=π.expectedDuration P :=
    (π.pairWorldLeft_measurePreserving ρ P).hasLaw.integral_comp π.measurable_realizedDuration.aestronglyMeasurable
  have heU : (∫ ω,U ω ∂μ)=ρ.expectedDuration P :=
    (π.pairWorldRight_measurePreserving ρ P).hasLaw.integral_comp ρ.measurable_realizedDuration.aestronglyMeasurable
  rw [← heT,← heU,← integral_sub hT hU]
  exact abs_integral_le_integral_abs

/-- The zero-order duration response in the hidden-weight experiment. -/
theorem RandomizedPolicy.durationMean_square_regret_le (π ρ : RandomizedPolicy n) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0<c)
    (hOpt : ρ.scalarObjective P w c=optimalScalarValue P w c) :
    (π.expectedDuration P-ρ.expectedDuration P)^2≤
      8*(optimalScalarValue P w c-π.scalarObjective P w c)/c := by
  have hr : 0≤optimalScalarValue P w c-π.scalarObjective P w c :=
    sub_nonneg.mpr (scalarObjective_le_optimal π P hP hw.le hc.le)
  have h := (π.abs_expectedDuration_difference_le ρ P).trans (π.duration_stability ρ P hP hw hc hOpt)
  have hSq := pow_le_pow_left₀ (abs_nonneg (π.expectedDuration P-ρ.expectedDuration P)) h 2
  simpa only [sq_abs,Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) hr) hc.le)] using hSq

end ProphetSecretary.Model
