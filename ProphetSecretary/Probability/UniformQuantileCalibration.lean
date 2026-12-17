import ProphetSecretary.Probability.UniformOrderStatisticSecondMoment

/-!
# Calibration moments at a rounded empirical rank

Rounding `mρ` upward changes the mean of the selected uniform quantile
by at most `1/(m+1)`. Its mean-square error is at most `2/m`.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Probability
open ProphetSecretary.Model

/-- Exact uniform quantile moments imply explicit rounded-rank calibration errors. -/
theorem uniformQuantile_calibration_moments (m r : ℕ) (hr0 : 0<r) (hrm : r≤m)
    {ρ : ℝ} (hρ : ρ∈Icc (0:ℝ) 1) (hLower : (m:ℝ)*ρ≤r) (hUpper : (r:ℝ)≤(m:ℝ)*ρ+1) :
    |∫ a,uniformQuantile m r hr0 hrm a-ρ ∂Instance.clocksLaw m|≤1/((m:ℝ)+1) ∧
    (∫ a,(uniformQuantile m r hr0 hrm a-ρ)^2 ∂Instance.clocksLaw m)≤2/(m:ℝ) := by
  have hm : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le hr0 hrm)
  have hN : (0:ℝ)<(m:ℝ)+1 := by positivity
  have hN2 : (0:ℝ)<(m:ℝ)+2 := by positivity
  have hT : Integrable (uniformQuantile m r hr0 hrm) (Instance.clocksLaw m) := by
    simpa only [pow_one] using integrable_uniformQuantile_pow m r hr0 hrm 1
  have hT2 := integrable_uniformQuantile_pow m r hr0 hrm 2
  let b := (r:ℝ)/((m:ℝ)+1)-ρ
  have hbNum : |(r:ℝ)-((m:ℝ)+1)*ρ|≤1 := by
    rw [abs_le]
    constructor <;> nlinarith [hρ.1,hρ.2,hLower,hUpper]
  have hb : |b|≤1/((m:ℝ)+1) := by
    have he : b=((r:ℝ)-((m:ℝ)+1)*ρ)/((m:ℝ)+1) := by dsimp [b]; field_simp
    rw [he,abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right hbNum hN.le
  have hMean : (∫ a,uniformQuantile m r hr0 hrm a-ρ ∂Instance.clocksLaw m)=b := by
    rw [integral_sub hT (integrable_const _),integral_uniformQuantile]
    simp only [integral_const,probReal_univ,one_smul]
    rfl
  refine ⟨hMean ▸ hb,?_⟩
  have hSq : (∫ a,(uniformQuantile m r hr0 hrm a-ρ)^2 ∂Instance.clocksLaw m)=
      (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-2*ρ*((r:ℝ)/((m:ℝ)+1))+ρ^2 := by
    have he (t : ℝ) : (t-ρ)^2=(t^2-2*ρ*t)+ρ^2 := by ring
    simp_rw [he]
    rw [integral_add (f:=fun a => uniformQuantile m r hr0 hrm a^2-2*ρ*uniformQuantile m r hr0 hrm a)
        (g:=fun _ => ρ^2) (hT2.sub (hT.const_mul (2*ρ))) (integrable_const _),
      integral_sub (f:=fun a => uniformQuantile m r hr0 hrm a^2) (g:=fun a => 2*ρ*uniformQuantile m r hr0 hrm a) hT2 (hT.const_mul (2*ρ)),
      integral_const_mul,integral_uniformQuantile,integral_uniformQuantile_sq]
    simp only [integral_const,probReal_univ,one_smul]
  have hVarEq : (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-((r:ℝ)/((m:ℝ)+1))^2=
      (r:ℝ)*((m:ℝ)+1-r)/(((m:ℝ)+1)^2*((m:ℝ)+2)) := by field_simp; ring
  have hNum : (r:ℝ)*((m:ℝ)+1-r)≤((m:ℝ)+1)^2 := by nlinarith [sq_nonneg ((r:ℝ)-((m:ℝ)+1)/2)]
  have hVar : (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-((r:ℝ)/((m:ℝ)+1))^2≤1/((m:ℝ)+2) := by
    rw [hVarEq]
    calc
      _ ≤ ((m:ℝ)+1)^2/(((m:ℝ)+1)^2*((m:ℝ)+2)) := div_le_div_of_nonneg_right hNum (by positivity)
      _ = _ := by field_simp
  have hbSq : b^2≤1/((m:ℝ)+1)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg b) hb 2
    simpa only [sq_abs,div_pow,one_pow] using h
  have hInv1 : 1/((m:ℝ)+2)≤1/(m:ℝ) := one_div_le_one_div_of_le hm (by linarith)
  have hInv2 : 1/((m:ℝ)+1)^2≤1/(m:ℝ) := one_div_le_one_div_of_le hm (by nlinarith [sq_nonneg (m:ℝ)])
  rw [hSq]
  have hAlgebra : (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-2*ρ*((r:ℝ)/((m:ℝ)+1))+ρ^2=
      ((r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-((r:ℝ)/((m:ℝ)+1))^2)+b^2 := by dsimp [b]; ring
  rw [hAlgebra]
  calc
    _ ≤ 1/((m:ℝ)+2)+1/((m:ℝ)+1)^2 := add_le_add hVar hbSq
    _ ≤ 1/(m:ℝ)+1/(m:ℝ) := add_le_add hInv1 hInv2
    _ = _ := by ring

end ProphetSecretary.Probability
