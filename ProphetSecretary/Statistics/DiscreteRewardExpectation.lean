import ProphetSecretary.Statistics.DiscreteCalibrationMaster
import ProphetSecretary.Analysis.LargeFirstMomentSurplus

/-!
# Absorbing signed errors in the discrete calibration master bound

A fixed gap-minimizing coefficient controls the selected coefficient
through the quadratic diameter estimate. The signed target error is
still defined at a fixed ratio minimizer; only its mean and second
moment enter the weighted Young inequality below.
-/

open MeasureTheory
namespace ProphetSecretary.Statistics.Calibration

lemma discreteCoefficient_error_absorption {μ D F z z₀ e : ℝ} (hμ : 0<μ) (hD : 0<D)
    (hDistance : (z-z₀)^2≤D*F) :
    z*e≤z₀*e+(μ/4)*F+(D/μ)*e^2 := by
  have hScaled := mul_le_mul_of_nonneg_left hDistance (sq_nonneg μ)
  have hSquare := sq_nonneg (μ*(z-z₀)-2*D*e)
  have hMul : (μ*((z-z₀)*e))*(4*D)≤(μ^2/4*F+D*e^2)*(4*D) := by
    nlinarith only [hScaled,hSquare]
  have hYoung := (mul_le_mul_iff_left₀ (by positivity : 0<4*D)).mp hMul
  have hStep : (z-z₀)*e≤(μ/4)*F+(D/μ)*e^2 := by
    calc
      _ ≤ (μ^2/4*F+D*e^2)/μ := (le_div_iff₀ hμ).mpr (by nlinarith only [hYoung])
      _ = _ := by field_simp
  nlinarith only [hStep]

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integral_discreteCoefficient_error (ν : Measure Ω) [IsProbabilityMeasure ν]
    {F Z e : Ω → ℝ} {μ D z₀ : ℝ} (hμ : 0<μ) (hD : 0<D)
    (hF : Integrable F ν) (he : Integrable e ν) (he2 : Integrable (fun x => e x^2) ν)
    (hZe : Integrable (fun x => Z x*e x) ν)
    (hDistance : ∀ᵐ x ∂ν,(Z x-z₀)^2≤D*F x) :
    (∫ x,Z x*e x ∂ν)≤z₀*(∫ x,e x ∂ν)+(μ/4)*(∫ x,F x ∂ν)+(D/μ)*(∫ x,e x^2 ∂ν) := by
  have hI := ((he.const_mul z₀).add (hF.const_mul (μ/4))).add (he2.const_mul (D/μ))
  have h := integral_mono_ae hZe hI (hDistance.mono (fun x hx => discreteCoefficient_error_absorption hμ hD hx))
  simp only [Pi.add_apply] at h
  rw [integral_add (f:=fun x => z₀*e x+(μ/4)*F x) (g:=fun x => (D/μ)*e x^2)
      ((he.const_mul z₀).add (hF.const_mul (μ/4))) (he2.const_mul (D/μ)),
    integral_add (f:=fun x => z₀*e x) (g:=fun x => (μ/4)*F x)
      (he.const_mul z₀) (hF.const_mul (μ/4)),integral_const_mul,integral_const_mul,integral_const_mul] at h
  exact h

/-- The discrete master bound and actual signed error moments give
an explicit expected reward surplus before splitting moment classes. -/
theorem discrete_expected_reward_from_moments (ν : Measure Ω) [IsProbabilityMeasure ν]
    {F r Z e R : Ω → ℝ} {μ D z₀ cM m KR KE KQ : ℝ}
    (hμ : 0<μ) (hD : 0<D) (hm : 0<m) (hz₀ : 0≤z₀) (hz₀Hi : z₀≤1/4) (hKE : 0≤KE)
    (hF : Integrable F ν) (hr : Integrable r ν) (he : Integrable e ν)
    (he2 : Integrable (fun x => e x^2) ν) (hZe : Integrable (fun x => Z x*e x) ν) (hR : Integrable R ν)
    (hDistance : ∀ᵐ x ∂ν,(Z x-z₀)^2≤D*F x)
    (hRegret : (∫ x,r x ∂ν)≤KR/m) (hMean : (∫ x,e x ∂ν)≤KE/m)
    (hSecond : (∫ x,e x^2 ∂ν)≤KQ/m)
    (hMaster : ∀ᵐ x ∂ν,(μ/2)*F x-r x-Z x*e x≤R x-cM) :
    cM+(μ/4)*(∫ x,F x ∂ν)-(KR+KE/4+D*KQ/μ)/m≤∫ x,R x ∂ν := by
  have hCov := integral_discreteCoefficient_error ν hμ hD hF he he2 hZe hDistance
  have hMean' : z₀*(∫ x,e x ∂ν)≤(1/4)*(KE/m) :=
    (mul_le_mul_of_nonneg_left hMean hz₀).trans (mul_le_mul_of_nonneg_right hz₀Hi (div_nonneg hKE hm.le))
  have hSecond' := mul_le_mul_of_nonneg_left hSecond (div_nonneg hD.le hμ.le)
  have hCov' : (∫ x,Z x*e x ∂ν)≤(μ/4)*(∫ x,F x ∂ν)+(KE/4+D*KQ/μ)/m := by
    have h := hCov.trans (add_le_add (add_le_add hMean' le_rfl) hSecond')
    exact h.trans_eq (by ring)
  have hI := ((hF.const_mul (μ/2)).sub hr).sub hZe
  have h := integral_mono_ae hI (hR.sub (integrable_const cM)) hMaster
  simp only [Pi.sub_apply] at h
  rw [integral_sub (f:=fun x => (μ/2)*F x-r x) (g:=fun x => Z x*e x)
      ((hF.const_mul (μ/2)).sub hr) hZe,
    integral_sub (f:=fun x => (μ/2)*F x) (g:=r) (hF.const_mul (μ/2)) hr,
    integral_sub (f:=R) (g:=fun _ => cM) hR (integrable_const cM),
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  have hCost : KR/m+(KE/4+D*KQ/μ)/m=(KR+KE/4+D*KQ/μ)/m := by ring
  nlinarith only [h,hCov',hRegret,hCost]

end ProphetSecretary.Statistics.Calibration
