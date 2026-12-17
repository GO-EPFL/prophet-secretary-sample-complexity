import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# An explicit step for the fourth-root response error

The step depends on the information bound, coefficient floor, and desired
response tolerance, before any instance size or marginal laws are chosen.
-/
namespace ProphetSecretary.Analysis

lemma durationResponse_fourthRoot_error {I α e h w c : ℝ}
    (hα : 0<α) (he : 0<e) (hh : 0≤h) (hw : w≤1) (hc : α≤c)
    (hstep : h≤(α/16)*(e/(Real.sqrt I+1))^4) :
    Real.sqrt I*Real.sqrt (Real.sqrt (16*w*h/c))≤e := by
  let r := e/(Real.sqrt I+1)
  have hr : 0<r := div_pos he (by positivity)
  have hc0 : 0<c := hα.trans_le hc
  have hScale : 16*w*h/c≤r^4 := by
    have hwStep : 16*w*h≤16*h := by
      nlinarith only [mul_le_mul_of_nonneg_right hw hh]
    have h₁ := div_le_div_of_nonneg_right hwStep hc0.le
    have h₂ := div_le_div_of_nonneg_left (by positivity : 0≤16*h) hα hc
    have h₃ : 16*h/α≤r^4 := by
      apply (div_le_iff₀ hα).mpr
      have hm := mul_le_mul_of_nonneg_left hstep (by norm_num : (0:ℝ)≤16)
      change 16*h≤16*((α/16)*r^4) at hm
      have heq : 16*((α/16)*r^4)=α*r^4 := by ring
      rw [heq] at hm
      simpa only [mul_comm α] using hm
    exact h₁.trans (h₂.trans h₃)
  have hRoot := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hScale)
  have hpow : r^4=(r^2)^2 := by ring
  rw [hpow,Real.sqrt_sq (sq_nonneg r),Real.sqrt_sq hr.le] at hRoot
  have hbound := mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg I)
  have heq : r*(Real.sqrt I+1)=e := div_mul_cancel₀ _ (by positivity)
  have hsmall : Real.sqrt I*r≤e := by nlinarith only [heq,hr.le]
  exact hbound.trans hsmall

end ProphetSecretary.Analysis
