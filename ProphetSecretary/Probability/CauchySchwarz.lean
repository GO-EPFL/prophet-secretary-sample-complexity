import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cauchy--Schwarz for real score expectations
-/

open MeasureTheory
namespace ProphetSecretary.Probability
variable {Ω : Type*} [MeasurableSpace Ω]

lemma abs_integral_mul_le_sqrt_sq (μ : Measure Ω) {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x,f x*g x ∂μ|≤Real.sqrt (∫ x,(f x)^2 ∂μ)*Real.sqrt (∫ x,(g x)^2 ∂μ) := by
  have hConj : (2:ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hF : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hG : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq hConj hF hG
  have hPower (x : ℝ) : ‖x‖^(2:ℝ)=x^2 := by
    rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  simp only [hPower,← Real.sqrt_eq_rpow] at h
  exact abs_integral_le_integral_abs.trans (by simpa only [abs_mul,Real.norm_eq_abs] using h)

end ProphetSecretary.Probability
