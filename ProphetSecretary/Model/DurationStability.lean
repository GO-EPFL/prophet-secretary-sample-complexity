import ProphetSecretary.Model.OrderedPolicyObjectives
import ProphetSecretary.Model.DurationCoefficientValue

/-!
# Expected duration stability

Earlier and later acceptance rules compare the same trajectory at the two
duration coefficients. Optimizing their scalar comparison yields the
square-root bound, including zero regret.
-/
open MeasureTheory Set
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- Paper label `thm:outcome-stability`. The policies use independent seeds
and share the complete online vector and arrival clocks. -/
theorem RandomizedPolicy.duration_stability (π ρ : RandomizedPolicy n) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0<c)
    (hopt : ρ.scalarObjective P w c=optimalScalarValue P w c) :
    π.expectedDurationDifference ρ P≤
      Real.sqrt (8*(optimalScalarValue P w c-π.scalarObjective P w c)/c) := by
  let r := optimalScalarValue P w c-π.scalarObjective P w c
  let Δ := π.expectedDurationDifference ρ P
  have hr : 0≤r := sub_nonneg.mpr (scalarObjective_le_optimal π P hP hw.le hc.le)
  have hΔ : 0≤Δ := π.expectedDurationDifference_nonnegative ρ P
  have hΔ1 : Δ≤1 := π.expectedDurationDifference_le_one ρ P
  have hstep (h : ℝ) (hh : 0<h) (hhc : h≤c/2) : h*Δ≤r+2*h^2/c := by
    have H := π.durationDifference_valueComparison ρ P hP (w := w) (c := c) (h := h) hw.le (by linarith) (by linarith)
    rw [hopt] at H
    have G := P.durationCoefficient_secondDifference_le hP hw hc hh.le hhc
    change h*Δ≤r+2*h^2/c
    dsimp only [r]
    linarith only [H,G]
  change Δ≤Real.sqrt (8*r/c)
  by_cases hr0 : r=0
  · rw [hr0,mul_zero,zero_div,Real.sqrt_zero]
    apply le_of_forall_pos_le_add
    intro ε hε
    let h := min (c/2) (c*ε/2)
    have hh : 0<h := lt_min (by positivity) (by positivity)
    have hsmall : h≤c/2 := min_le_left _ _
    have hεBound : h≤c*ε/2 := min_le_right _ _
    have hs := hstep h hh hsmall
    rw [hr0,zero_add] at hs
    have he : 2*h^2/c=h*(2*h/c) := by ring
    rw [he] at hs
    have hd : Δ≤2*h/c := (mul_le_mul_iff_right₀ hh).mp hs
    have hε' : 2*h/c≤ε := (div_le_iff₀ hc).mpr (by linarith only [hεBound])
    simpa only [zero_add] using hd.trans hε'
  · have hrp : 0<r := lt_of_le_of_ne hr (Ne.symm hr0)
    by_cases hsmall : r≤c/2
    · let h := Real.sqrt (c*r/2)
      have hh : 0<h := Real.sqrt_pos.mpr (by positivity)
      have hsquare : h^2=c*r/2 := Real.sq_sqrt (by positivity)
      have hhc : h≤c/2 := by
        have hc2 : 0≤c/2 := by positivity
        nlinarith only [hsquare,hsmall,hc2,mul_le_mul_of_nonneg_left hsmall hc.le]
      have hs := hstep h hh hhc
      have hrEq : 2*h^2/c=r := by rw [hsquare]; field_simp
      rw [hrEq] at hs
      have hs2 : (h*Δ)^2≤(2*r)^2 := pow_le_pow_left₀ (mul_nonneg hh.le hΔ) (by linarith only [hs]) 2
      rw [mul_pow,hsquare] at hs2
      have hSquare : Δ^2≤8*r/c := by
        apply (le_div_iff₀ hc).mpr
        have hmul : r*(c*Δ^2)≤r*(8*r) := by nlinarith only [hs2]
        simpa only [mul_comm c] using (mul_le_mul_iff_right₀ hrp).mp hmul
      exact (Real.le_sqrt hΔ (by positivity)).mpr hSquare
    · have hR : (1:ℝ)≤8*r/c := (le_div_iff₀ hc).mpr (by linarith only [lt_of_not_ge hsmall,hr])
      have hS : (1:ℝ)≤Real.sqrt (8*r/c) := by
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa only [one_pow] using hR)
      exact hΔ1.trans hS

end ProphetSecretary.Model
