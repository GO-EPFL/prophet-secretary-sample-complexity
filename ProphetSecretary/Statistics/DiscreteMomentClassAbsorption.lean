import ProphetSecretary.Analysis.LargeFirstMomentSurplus
import Mathlib.Tactic.Linarith

/-!
# A uniform reward constant across the two first-moment classes

The large first-moment class has a scalar-gap floor of order `1/(1+L)`.
The condition `L≤2 log m` makes this surplus dominate the polynomial
logarithmic error. A fixed threshold, chosen before the instance and
its size, covers every remaining small sample budget by nonnegative reward.
-/

open Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis

/-- Explicit numerical costs precede the sample budget and instance
parameters; the resulting constant is uniform in all of them. -/
theorem exists_discrete_two_class_constant (μ A η S₀ : ℝ)
    (hμ : 0<μ) (hA : 0≤A) (hη : 0<η) (hS₀ : 0≤S₀) :
    ∃ K : ℝ,0<K ∧ ∀ (m : ℕ),1≤m → ∀ s L G R cM : ℝ,
      0≤s → 0≤L → s≤L → L≤2*Real.log (m:ℝ) → 0≤G → 0≤R → cM≤1 →
      (S₀<s → η/(1+L)≤G) →
      (2≤m → cM+(μ/4)*G-A*(1+s*(1+s)+(if s≤S₀ then 1 else 1+L))/(m:ℝ)≤R) →
      cM-K/(m:ℝ)≤R := by
  obtain ⟨m₀,hm₀,hLargeBudget⟩ := exists_largeFirstMomentSurplus_threshold
    (A:=μ*η/4) (K:=4*A) (by positivity) (by positivity)
  let Klow := A*(2+S₀*(1+S₀))
  let K := max 1 (max (m₀:ℝ) Klow)
  have hK : 0<K := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro m hm s L G R cM hs hL hsL hLlog hG hR hCM hFloor hSurplus
  have hmR : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<1) hm)
  by_cases hBudget : m₀≤m
  · have hm2 : 2≤m := by omega
    have hMain := hSurplus hm2
    by_cases hLow : s≤S₀
    · rw [if_pos hLow] at hMain
      have hS : s*(1+s)≤S₀*(1+S₀) := mul_le_mul hLow (add_le_add le_rfl hLow) (by linarith only [hs]) hS₀
      have hCost : A*(1+s*(1+s)+1)/(m:ℝ)≤Klow/(m:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hS]) hA) hmR.le
      have hKlow : Klow≤K := (le_max_right _ _).trans (le_max_right _ _)
      have hKdiv := div_le_div_of_nonneg_right hKlow hmR.le
      have hGain : 0≤(μ/4)*G := by positivity
      nlinarith only [hMain,hCost,hKdiv,hGain]
    · rw [if_neg hLow] at hMain
      let x := 2*Real.log (m:ℝ)
      let b := 1+x
      have hx : 0≤x := hL.trans hLlog
      have hb : 1≤b := by dsimp [b]; linarith only [hx]
      have hb0 : 0<b := by linarith only [hb]
      have hFloor' := hFloor (lt_of_not_ge hLow)
      have hGap : η/b≤G :=
        (div_le_div_of_nonneg_left hη.le (by linarith only [hL] : 0<1+L) (by dsimp [b]; linarith only [hLlog])).trans hFloor'
      have hPow : b≤b^4 := by
        simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : (1:ℕ)≤4)
      have hGap4 : (μ*η/4)/b^4≤(μ/4)*G := by
        have hDown := div_le_div_of_nonneg_left (by positivity : 0≤μ*η/4) hb0 hPow
        have hUp := mul_le_mul_of_nonneg_left hGap (by positivity : 0≤μ/4)
        have hUp' : (μ*η/4)/b≤(μ/4)*G := by
          calc
            _ = (μ/4)*(η/b) := by ring
            _ ≤ _ := hUp
        exact hDown.trans hUp'
      have hST : s*(1+s)≤L*(1+L) := mul_le_mul hsL (add_le_add le_rfl hsL) (by linarith only [hs]) hL
      have hLX : L*(1+L)≤x*(1+x) := mul_le_mul hLlog (add_le_add le_rfl hLlog) (by linarith only [hL]) hx
      have hCostNum : A*(1+s*(1+s)+(1+L))≤4*A*(1+x*(1+x)) := by
        have hPoly : 1+s*(1+s)+(1+L)≤4*(1+x*(1+x)) := by nlinarith only [hST,hLX,hLlog,hx]
        exact (mul_le_mul_of_nonneg_left hPoly hA).trans_eq (by ring)
      have hCost := div_le_div_of_nonneg_right hCostNum hmR.le
      have hLarge := hLargeBudget m hBudget
      change 0≤(μ*η/4)/b^4-(4*A)*(1+x*(1+x))/(m:ℝ)-1/Real.sqrt (m:ℝ) at hLarge
      have hInv : 0≤1/Real.sqrt (m:ℝ) := by positivity
      have hKdiv : 0≤K/(m:ℝ) := div_nonneg hK.le hmR.le
      nlinarith only [hMain,hGap4,hCost,hLarge,hInv,hKdiv]
  · have hmK : (m:ℝ)≤K :=
      (by exact_mod_cast (le_of_lt (lt_of_not_ge hBudget)) : (m:ℝ)≤m₀).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hKdiv : 1≤K/(m:ℝ) := (one_le_div hmR).mpr hmK
    linarith only [hCM,hKdiv,hR]

end ProphetSecretary.Statistics.Calibration
