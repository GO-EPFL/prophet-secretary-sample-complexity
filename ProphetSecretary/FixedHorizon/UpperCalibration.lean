import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

/-!
# Calibration estimates at a finite horizon

All response and calibration estimates below are deterministic. They can be
applied to each conditional policy separately, including the two end ranks.
-/

namespace ProphetSecretary.FixedHorizon

/-- Secant slopes convert the diameter estimate into a late duration difference. -/
theorem late_response_of_diameter
    {gLo g₀ gHi tLo tHi C d a early late : ℝ}
    (hd : 0 < d)
    (hdiam : a * d ^ 2 ≤ gLo + gHi)
    (htight : g₀ ≤ a / 4 * d ^ 2)
    (hleft : gLo + d * (tLo - C) ≤ g₀)
    (hright : gHi - d * (tHi - C) ≤ g₀)
    (hearly : early ≤ a * d / 4)
    (hsplit : tHi - tLo ≤ early + late) :
    a * d / 4 ≤ late := by
  have h : a * d / 2 ≤ tHi - tLo := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hdiam, htight, hleft, hright]
  linarith

/-- The contribution of early identities and the contribution of collisions
together bound the squared mass near the initial acceptance thresholds. -/
theorem early_mass_comparison
    {A sq U T C c h t₀ g sel : ℝ}
    (hc : 0 ≤ c)
    (hcc : 2 * (1 + A) * c ≤ C)
    (hS : 0 ≤ A - U)
    (hoverlap : A ^ 2 - sq ≤ 2 * (1 + A) * (A - U))
    (hlower : (T - t₀) * A + c * sq ≤ sel)
    (hshift : sel ≤ C * U + g / h) :
    c * A ^ 2 ≤ (C - T + t₀) * A + g / h := by
  have h1 := mul_le_mul_of_nonneg_left hoverlap hc
  have h2 := mul_le_mul_of_nonneg_right hcc hS
  linarith only [h1, h2, hlower, hshift]

/-- Evaluating the population optimizer at the empirical minimizer gives
the random supporting-line estimate for the empirical scalar gap. -/
theorem empirical_target_support
    {MQ zmin zQ zStar T C Γ VQ RQ TQ RP MP B D : ℝ}
    (hmin : zmin ≤ zQ) (hM : 0 ≤ MQ) (hΓ : C ≤ Γ)
    (hslope : 0 ≤ (zQ - zStar) * (T - Γ))
    (hopt : RP + zStar * T = Γ * (MP + zStar))
    (hfeas : RQ + zQ * TQ ≤ VQ)
    (hB : B = (RQ + zStar * TQ - Γ * MQ) - (RP + zStar * T - Γ * MP))
    (hD : D = TQ - T) :
    zmin * (Γ - C) + B + (zQ - zStar) * D ≤ VQ - C * (MQ + zQ) := by
  rw [hB, hD]
  have hx := mul_nonneg (show 0 ≤ MQ + zQ - zmin by linarith) (sub_nonneg.mpr hΓ)
  linarith only [hopt, hfeas, hslope, hx]

/-- A common error bound at interior ranks and at the two endpoints.
The first endpoint may cost the entire minimum coefficient, while the last
endpoint has a shortfall paid for by the squared order-statistic error. -/
theorem rank_duration_estimates
    {z zStar zmin zmax T Y y δ : ℝ}
    (hmin : zmin ≤ zStar) (hmax : zStar ≤ zmax)
    (hδ : 0 ≤ δ) (hy : y ≤ 3 / 4)
    (hrank : (z = zmin ∧ Y ≤ T) ∨
      (Y - δ ≤ T ∧ T ≤ Y ∧ zmin ≤ z ∧ z ≤ zmax) ∨
      (z = zmax ∧ T ≤ Y ∧ 7 / 8 ≤ T)) :
    Y - δ - 8 * (Y - y) ^ 2 ≤ T ∧
      (z - zStar) * (T - Y) ≤ (zmax - zmin) * δ := by
  have hs : 0 ≤ (zmax - zmin) * δ := mul_nonneg (by linarith) hδ
  rcases hrank with ⟨rfl,h⟩ | ⟨hl,hu,h1,h2⟩ | ⟨rfl,h,hT⟩
  · exact ⟨by nlinarith [sq_nonneg (Y-y)],
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hs⟩
  · refine ⟨by nlinarith [sq_nonneg (Y-y)], ?_⟩
    have haux := mul_le_mul_of_nonneg_right (show zStar-z ≤ zmax-zmin by linarith)
      (show 0 ≤ Y - T by linarith)
    have haux' := mul_le_mul_of_nonneg_left (show Y-T ≤ δ by linarith)
      (show 0 ≤ zmax - zmin by linarith)
    linarith only [haux, haux']
  · have hy' : 1 / 8 ≤ Y - y := by linarith
    refine ⟨?_, (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans hs⟩
    nlinarith [sq_nonneg (Y-y-1/8)]

/-- The transfer from full empirical policies to the two branches that
agree up to time s. Only the full-policy duration errors enter. -/
theorem late_duration_transfer
    {s tPlus tMinus uPlus uMinus Δ : ℝ}
    (hs : 0 < s) (ht : tPlus ≤ 1)
    (hΔ : 0 ≤ Δ) (hsame : s < uMinus → Δ = uPlus - uMinus) :
    (if 2*s < tMinus then tPlus-tMinus else 0) -
      |uPlus - tPlus| - (1 + 1/s) * |uMinus - tMinus| ≤ Δ := by
  have hx : 0 ≤ 1/s * |uMinus-tMinus| := mul_nonneg (by positivity) (abs_nonneg _)
  split_ifs with he
  · by_cases hu : s < uMinus
    · rw [hsame hu]
      linarith only [hx, le_abs_self (uMinus - tMinus), neg_le_abs (uPlus - tPlus)]
    · have hbig : 1 ≤ 1/s * |uMinus-tMinus| := by
        rw [one_div, le_inv_mul_iff₀ hs]
        linarith [neg_le_abs (uMinus-tMinus)]
      linarith [abs_nonneg (uPlus-tPlus), abs_nonneg (uMinus-tMinus)]
  · linarith [abs_nonneg (uPlus-tPlus), abs_nonneg (uMinus-tMinus)]

/-- Convert the selected weighted payoff into a reward guarantee, allowing
the first-rank overshoot and the downward shift of the duration target. -/
theorem tilted_calibration_reward
    {R T M z zmin g G C μ r W e ρ shift Y : ℝ}
    (hM : μ ≤ M) (hμ : 0 ≤ μ) (hg : 0 ≤ g)
    (hz : 0 ≤ z) (hzmin : zmin ≤ z)
    (hden : M + z ≤ 1) (hG : g * (M + z) ≤ G)
    (hr : R - C * M = G - r - z * (T-C))
    (hρ : ρ ≤ C + g + W)
    (hY : Y = ρ - shift + e) (hshift : 0 ≤ shift)
    (hbound : T ≤ Y ∨ (z = zmin ∧ T ≤ Y+1 ∧ zmin ≤ μ/2*G)) :
    μ/2*G - r - z * (e+W) + zmin * shift ≤ R - C * M := by
  have hG0 : 0 ≤ G := le_trans (mul_nonneg hg (by linarith)) hG
  have hslack : μ * G ≤ G-z*g := by
    have h1 := mul_le_mul_of_nonneg_right hG hz
    have h2 := mul_le_mul_of_nonneg_right hden (show 0 ≤ z*g from mul_nonneg hz hg)
    have h3 := mul_le_mul_of_nonneg_right hM hg
    have h4 := mul_le_mul_of_nonneg_right (show 0 ≤ 1-μ by linarith) (sub_nonneg.mpr hG)
    nlinarith [mul_nonneg (show 0 ≤ μ by linarith) (show 0 ≤ (1-M-z)*g by nlinarith)]
  rw [hr]
  have hb := mul_le_mul_of_nonneg_right hzmin hshift
  rcases hbound with h | ⟨h,hT,hpay⟩
  · have h1 := mul_le_mul_of_nonneg_left (show T-C ≤ g+W-shift+e by linarith) hz
    linarith [mul_nonneg hμ hG0]
  · have h1 := mul_le_mul_of_nonneg_left (show T-C ≤ g+W-shift+e+1 by linarith) hz
    linarith

end ProphetSecretary.FixedHorizon
