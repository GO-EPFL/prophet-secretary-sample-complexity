import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local fourth-moment alternative to uniform empirical CDF bounds

Condition on the candidate clock. If an action changes, its local discrepancy
must exceed the distance to the continuation threshold times the regret price.
A fourth-moment bound gives a Cauchy kernel in that distance. Changing
variables by the continuation absorbs the duration derivative and integrates
that kernel even when the continuation has jumps.
-/

open MeasureTheory Set

namespace ProphetSecretary.FixedHorizon

/-- The Jacobian formula simultaneously permits jumps and controls small slopes.
The quantity f is the centered, scaled continuation and D its derivative. -/
theorem jackpot_cauchy_integral {S : Set ℝ} {f D : ℝ → ℝ} {a l r : ℝ}
    (ha : 0 ≤ a) (hlr : l ≤ r) (hS : MeasurableSet S) (hf : MonotoneOn f S)
    (hRange : ∀ u ∈ S, f u ∈ Icc l r)
    (hderiv : ∀ u ∈ S, HasDerivWithinAt f (D u) S u) :
    (∫ u in S, a * (D u * (1 + f u ^ 2)⁻¹)) ≤ a * Real.pi := by
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ ha
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    hS hderiv hf (fun x => (1 + x ^ 2)⁻¹)
  simp only [smul_eq_mul] at h
  rw [← h]
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
    exact (continuous_const.add (continuous_id.pow 2)).inv₀ fun x => by
      change (1:ℝ) + x^2 ≠ 0
      positivity
  have hi : IntegrableOn (fun x : ℝ => (1 + x ^ 2)⁻¹) (Icc l r) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hsub : f '' S ⊆ Icc l r := by
    rintro _ ⟨u,hu,rfl⟩
    exact hRange u hu
  have hpos : 0 ≤ᵐ[volume.restrict (Icc l r)] (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
    Filter.Eventually.of_forall fun x => by change (0:ℝ) ≤ _; positivity
  apply (setIntegral_mono_set hi hpos (Filter.Eventually.of_forall hsub)).trans
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
  have hEq : (∫ x : ℝ in l..r, (1 + x ^ 2)⁻¹) = Real.arctan r - Real.arctan l :=
    integral_inv_one_add_sq
  rw [hEq]
  linarith only [Real.arctan_lt_pi_div_two r, Real.neg_pi_div_two_lt_arctan l]

/-- Pointwise moment majorization for the positive part after regret is charged.
Here y is the signed error and d the regret price times the absolute gap. -/
lemma jackpot_fourth_envelope {y d c : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    max 0 (|y| - d) * (1 + (d/c)^2) ≤ 2*c + 2/c^3 * y^4 := by
  have hpos : 0 ≤ 1 + (d/c)^2 := by positivity
  by_cases hy : |y| ≤ d
  · rw [max_eq_left (sub_nonpos.mpr hy), zero_mul]
    positivity
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hy))]
  have h₁ : |y| - d ≤ |y| := sub_le_self _ hd
  have h₂ : (d/c)^2 ≤ (|y|/c)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (div_le_div_of_nonneg_right (le_of_not_ge hy) hc.le)
  apply (mul_le_mul h₁ (add_le_add le_rfl h₂) hpos (abs_nonneg _)).trans
  have h4 : |y| ^ 4 = y ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  by_cases hcy : |y| ≤ c
  · have hfrac : |y| / c ≤ 1 := (div_le_one hc).mpr hcy
    have hs := pow_le_pow_left₀ (show 0 ≤ |y|/c by positivity) hfrac 2
    have hlt : 1 + (|y|/c)^2 ≤ 2 := by linarith
    have hprod := mul_le_mul hcy hlt (by positivity) hc.le
    nlinarith only [hprod, show 0 ≤ 2/c^3 * y^4 by positivity]
  · have hcy' := le_of_not_ge hcy
    rw [← h4]
    have hpow := pow_le_pow_left₀ hc.le hcy' 3
    have hprod := mul_le_mul_of_nonneg_right hcy' (pow_nonneg (abs_nonneg y) 3)
    have hprod' := mul_le_mul_of_nonneg_right hpow (abs_nonneg y)
    field_simp
    nlinarith only [hprod,hprod',pow_nonneg hc.le 4]

/-- Averaging the pointwise majorant at a fixed time. -/
theorem jackpot_fixed_time {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} {d c : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) (hi : Integrable (fun ω => max 0 (|Y ω| - d)) μ)
    (h4i : Integrable (fun ω => Y ω ^ 4) μ)
    (h4 : (∫ ω, Y ω ^ 4 ∂μ) ≤ 4*c^4) :
    (∫ ω, max 0 (|Y ω| - d) ∂μ) ≤ 10 * c * (1 + (d/c)^2)⁻¹ := by
  have h := integral_mono (hi.mul_const (1 + (d/c)^2))
    ((integrable_const (2*c)).add (h4i.const_mul (2/c^3)))
    (fun ω => jackpot_fourth_envelope (y := Y ω) hc hd)
  simp only [Pi.add_apply] at h
  rw [integral_mul_const, integral_add (integrable_const _) (h4i.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + (d/c)^2)).mpr
  apply h.trans
  rw [integral_const_mul]
  have h₁ := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / c^3 by positivity)
  have h₂ : 2 / c^3 * (4 * c^4) = 8*c := by field_simp; ring
  linarith only [h₁,h₂]

/-- The near-zone contribution of a fixed candidate is proportional to the
square of the local noise scale, including a factor for the continuation slope. -/
theorem jackpot_integrated_near {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set ℝ}
    {v T : ℝ → ℝ} {Y : ℝ → Ω → ℝ} {x z ρ c l r : ℝ}
    (hc : 0 < c) (hz : 0 < z) (hρ : 0 < ρ) (hlr : l ≤ r)
    (hS : MeasurableSet S) (hv : MonotoneOn v S)
    (hRange : ∀ u ∈ S, ρ * (v u - x) / c ∈ Icc l r)
    (hderiv : ∀ u ∈ S, HasDerivWithinAt v (z * T u) S u)
    (hT : ∀ u ∈ S, 0 ≤ T u)
    (hi : ∀ u ∈ S, Integrable (fun ω => max 0 (|Y u ω| - ρ * |v u - x|)) μ)
    (h4i : ∀ u ∈ S, Integrable (fun ω => Y u ω ^ 4) μ)
    (h4 : ∀ u ∈ S, (∫ ω, Y u ω ^ 4 ∂μ) ≤ 4*c^4)
    (houter : IntegrableOn (fun u => T u * (∫ ω, max 0 (|Y u ω| - ρ * |v u - x|) ∂μ)) S volume) :
    (∫ u in S, T u * (∫ ω, max 0 (|Y u ω| - ρ * |v u - x|) ∂μ)) ≤
      10 * c^2 / (ρ*z) * Real.pi := by
  let f := fun u => ρ * (v u - x) / c
  let D := fun u => ρ * (z * T u) / c
  let a := 10 * c^2 / (ρ*z)
  have hf : MonotoneOn f S := by
    intro u hu u' hu' hle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hv hu hu' hle) x) hρ.le) hc.le
  have hd : ∀ u ∈ S, HasDerivWithinAt f (D u) S u := by
    intro u hu
    exact (((hderiv u hu).sub_const x).const_mul ρ).div_const c
  have hK : IntegrableOn (fun u => D u * (1 + f u ^ 2)⁻¹) S volume := by
    have hcont : Continuous (fun y : ℝ => (1 + y ^ 2)⁻¹) := by
      exact (continuous_const.add (continuous_id.pow 2)).inv₀ fun y => by
        change (1:ℝ) + y^2 ≠ 0
        positivity
    have hsub : f '' S ⊆ Icc l r := by
      rintro _ ⟨u, hu, rfl⟩
      exact hRange u hu
    have hki : IntegrableOn (fun y : ℝ => (1 + y ^ 2)⁻¹) (f '' S) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set hsub
    simpa only [smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hS hd hf
        (fun y : ℝ => (1 + y ^ 2)⁻¹)).mp hki
  apply le_trans _ (jackpot_cauchy_integral (a := a) (by unfold a; positivity)
    hlr hS hf hRange hd)
  apply integral_mono_ae houter (hK.const_mul a)
  filter_upwards [ae_restrict_mem hS] with u hu
  have hF := jackpot_fixed_time μ hc (mul_nonneg hρ.le (abs_nonneg _))
    (hi u hu) (h4i u hu) (h4 u hu)
  apply (mul_le_mul_of_nonneg_left hF (hT u hu)).trans_eq
  have hsq : (ρ * |v u - x| / c)^2 = (f u)^2 := by
    simp only [f, div_pow, mul_pow, sq_abs]
  rw [hsq]
  change T u * (10 * c * (1 + f u ^ 2)⁻¹) = a * (D u * (1 + f u ^ 2)⁻¹)
  unfold a D
  field_simp

end ProphetSecretary.FixedHorizon
