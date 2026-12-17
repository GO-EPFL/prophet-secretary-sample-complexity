import ProphetSecretary.FixedHorizon.UpperLate
import ProphetSecretary.FixedHorizon.DurationResponse

/-!
# Uniform late duration response on finite product instances
-/

open MeasureTheory Set Filter
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

/-- The true late-response lemma. Both stopping times in the integrand are
computed by the canonical threshold rule on the same online sample path. -/
theorem late_duration_response {lo S μ : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
    (hS : 0 ≤ S) (hμ : 0 < μ) :
    ∃ s κ d₀ : ℝ, s ∈ Ioo (0 : ℝ) (1/4) ∧ 0 < κ ∧ 0 < d₀ ∧ d₀ ≤ lo/8 ∧
      ∀ (n : ℕ) (P : Instance n), (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) →
      P.totalFirstMoment ≤ S → μ ≤ P.expectedMaximum →
      ∀ z ∈ Icc lo (1/4 : ℝ), ∀ d ∈ Ioc (0:ℝ) d₀,
      scalarGap P 1 z ≤ κ*d^2 →
      κ*d ≤ ∫ ω, lateDifference P z d (2*s) ω ∂P.worldLaw (Measure.dirac ()) := by
  obtain ⟨κ,hκ,hresponse⟩ := optimizer_response hlo hl hS hμ
  obtain ⟨s,d₁,G,hs,hd₁,hsmall,hG,hcross⟩ :=
    small_crossingUnion hlo (by linarith : lo ≤ 1) hS hκ
  let d₀ := min d₁ (min 1 (G/κ))
  have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  refine ⟨s,κ,d₀,hs,hκ,hd₀,(min_le_left _ _).trans hsmall,?_⟩
  intro n P hcap hsP hm z hz d hd hgap
  have hP := P.integrable_maximum_of_bounded hcap
  obtain ⟨hd1,hd2⟩ := le_min_iff.mp hd.2
  obtain ⟨hd3,hd4⟩ := le_min_iff.mp hd2
  have hsmall' : d ≤ lo/2 := by linarith only [hd1,hsmall,hlo]
  have hd' : d < z := by linarith only [hsmall',hlo,hz.1]
  have hgap' : scalarGap P 1 z ≤ G := by
    have hsquare : d^2 ≤ d := by nlinarith only [hd.1,hd3]
    linarith only [hgap,mul_le_mul_of_nonneg_left hsquare hκ.le,
      (le_div_iff₀ hκ).mp hd4]
  have hprob := hcross n P hP hsP z ⟨hz.1,by linarith only [hz.2]⟩
    hgap' d ⟨hd.1.le,hd1⟩
  have hplus : 0 ≤ z+d := by linarith [hd.1]
  have hminus := sub_nonneg.mpr hd'.le
  let π₁ := P.valuePolicy hP zero_le_one hminus
  let π₂ := P.valuePolicy hP zero_le_one hplus
  have hfull := hresponse n P hcap hsP hm z hz d hd.1 hsmall' hgap π₁ π₂
    (P.valuePolicy_optimal hP zero_lt_one hminus)
    (P.valuePolicy_optimal hP zero_lt_one hplus)
  have hlate := lateDifference_lower P hP hd.1.le hd' (2*s)
  change π₂.expectedDuration P - π₁.expectedDuration P -
    (P.worldLaw (Measure.dirac ())).real (crossingUnion P z d (2*s)) ≤ _ at hlate
  linarith only [hfull, hprob, hlate]

end ProphetSecretary.FixedHorizon
