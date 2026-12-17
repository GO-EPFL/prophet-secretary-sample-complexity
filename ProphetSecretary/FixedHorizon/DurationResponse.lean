import ProphetSecretary.FixedHorizon.DurationFloor
import ProphetSecretary.Model.FiniteScalarDiameter
import ProphetSecretary.Model.IntervalScalarRatio

/-! # A quantitative response of the two true duration optimizers -/

open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n : ℕ}

/-- Transfer the manuscript's weight-space diameter estimate to the interval
of duration coefficients, including the two displaced coefficients. -/
theorem coefficient_diameter {lo S μ : ℝ}
    (hlo : 0 < lo) (hl : lo ≤ 1/2) (hS : 0 ≤ S) (hμ : 0 < μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (P : Instance n),
      (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) → P.totalFirstMoment ≤ S → μ ≤ P.expectedMaximum →
      ∀ a ∈ Icc lo (1/2:ℝ), ∀ b ∈ Icc lo (1/2:ℝ),
       (b-a)^2 ≤ K * (scalarGap P 1 a + scalarGap P 1 b) := by
  obtain ⟨D,hD,hdiam⟩ := finite_quadratic_scalar_diameter 1 S μ (lo/2)
    zero_lt_one hS hμ (by positivity)
  refine ⟨16*D, by positivity, ?_⟩
  intro n P hc hsum hmean a ha b hb
  have hP := P.integrable_maximum_of_bounded hc
  have hu {z : ℝ} (hz : z ∈ Icc lo (1/2:ℝ)) :
      1/(1+z) ∈ Icc (lo/2) (1-lo/2) := by
    have hd : 0 < 1+z := by linarith only [hlo,hz.1]
    constructor
    · apply (le_div_iff₀ hd).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hz.2 hlo.le, hl]
    · apply (div_le_iff₀ hd).mpr
      nlinarith only [hz.1,mul_le_mul_of_nonneg_left hz.2 hlo.le,hlo]
  have hnorm {z : ℝ} (hz : z ∈ Icc lo (1/2:ℝ)) :
      normalizedScalarGap P (1/(1+z)) ≤ scalarGap P 1 z := by
    have hz0 := hlo.le.trans hz.1
    have hr := hu hz
    have hn := normalizedScalarGap_nonnegative P hP
      (lam := 1/(1+z)) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h := normalizedScalarGap_duration_identity P hP hz0
    unfold scalarGap
    rw [one_mul, ← h]
    exact le_mul_of_one_le_left hn (by linarith)
  have hx := (hdiam n P hc hsum hmean _ (hu ha) _ (hu hb)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hnorm ha) (hnorm hb)) hD.le)
  have ha0 := hlo.trans_le ha.1
  have hb0 := hlo.trans_le hb.1
  have hd : 0 < (1+a)*(1+b) := by positivity
  have hd4 : (1+a)*(1+b) ≤ 4 := by
    exact (mul_le_mul (by linarith only [ha.2] : 1+a ≤ 2)
      (by linarith only [hb.2] : 1+b ≤ 2) (by positivity) (by norm_num)).trans (by norm_num)
  have he : (b-a)^2 = ((1+a)*(1+b))^2 * (1/(1+b)-1/(1+a))^2 := by
    rw [← mul_pow]
    field_simp
    ring
  rw [he, mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by nlinarith only [hd4,hd] :
    ((1+a)*(1+b))^2 ≤ 16) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hx (by norm_num))

/-- Before excluding early decisions, the duration response is linear
in the change of coefficient, with constants uniform in the horizon. -/
theorem optimizer_response {lo S μ : ℝ}
    (hlo : 0 < lo) (hl : lo ≤ 1/4) (hS : 0 ≤ S) (hμ : 0 < μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (n : ℕ) (P : Instance n),
      (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) → P.totalFirstMoment ≤ S → μ ≤ P.expectedMaximum →
      ∀ z ∈ Icc lo (1/4:ℝ), ∀ d : ℝ, 0 < d → d ≤ lo/2 →
      scalarGap P 1 z ≤ a*d^2 →
      ∀ π₁ π₂ : RandomizedPolicy n,
        π₁.scalarObjective P 1 (z-d) = optimalScalarValue P 1 (z-d) →
        π₂.scalarObjective P 1 (z+d) = optimalScalarValue P 1 (z+d) →
        2*a*d ≤ π₂.expectedDuration P - π₁.expectedDuration P := by
  obtain ⟨K, hK, hdiam⟩ := coefficient_diameter (lo := lo/2)
    (by positivity) (by linarith) hS hμ
  refine ⟨1/K, by positivity, ?_⟩
  intro n P hc hs hm z hz d hd hsmall hgap π₁ π₂ h₁ h₂
  have hP := P.integrable_maximum_of_bounded hc
  have hz0 := hlo.le.trans hz.1
  have h1 := gap_support P π₁ hP hz0 h₁
  have h2 := gap_support P π₂ hP hz0 h₂
  have h3 := hdiam n P hc hs hm (z-d) ⟨by linarith [hz.1],by linarith [hz.2]⟩
    (z+d) ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.mpr hK).le
  rw [← mul_assoc, one_div_mul_cancel hK.ne', one_mul] at h4
  apply le_of_mul_le_mul_left _ hd
  linarith only [hgap, h1, h2, h4]

end ProphetSecretary.FixedHorizon
