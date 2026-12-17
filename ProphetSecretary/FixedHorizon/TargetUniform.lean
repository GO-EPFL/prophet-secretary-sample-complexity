import ProphetSecretary.FixedHorizon.TargetFar
import ProphetSecretary.Analysis.LargeFirstMomentSurplus

/-! # A uniform lower estimate for the empirical target -/
open MeasureTheory Set Filter
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Analysis

theorem absorb_at_large_count {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℝ, 0 ≤ L → L ≤ 2*Real.log (m:ℝ) →
      R*(1+L)^2/(m:ℝ) ≤ η/(1+L) := by
  obtain ⟨m₀,_,h⟩ := exists_largeFirstMomentSurplus_threshold hη
    (show 0 ≤ 2*R by positivity)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  intro L hL hu
  let x := 2*Real.log (m:ℝ)
  have hx : 0 ≤ x := hL.trans hu
  have hle : (1+L)^2 ≤ 2*(1+x*(1+x)) := by
    apply (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl (show L ≤ x from hu)) 2).trans
    nlinarith only [sq_nonneg x]
  have hle' : 1+L ≤ (1+x)^4 := by
    apply (add_le_add le_rfl (show L ≤ x from hu)).trans
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) (by decide : 1 ≤ (4:ℕ))
  have h1 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle hR) (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  have h2 := div_le_div_of_nonneg_left hη.le (show 0 < 1+L by positivity) hle'
  have h3 : 0 ≤ η/(1+x)^4 - 2*R*(1+x*(1+x))/(m:ℝ) - 1/Real.sqrt (m:ℝ) := h m hm
  rw [show R*(2*(1+x*(1+x))) = 2*R*(1+x*(1+x)) by ring] at h1
  linarith only [h1,h2,h3,show 0 ≤ 1/Real.sqrt (m:ℝ) by positivity]

theorem empiricalTarget_uniform {lo S μ η : ℝ}
    (hlo : 0 < lo) (hl : lo ≤ 1/4) (hS : 0 ≤ S) (hμ : 0 < μ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (n : ℕ) (P : Instance n),
      (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) → μ ≤ P.expectedMaximum → P.expectedMaximum ≤ 1/64 →
      P.positiveCount ≤ 2*Real.log (m:ℝ) →
      (S < P.totalFirstMoment → ∀ z ∈ Icc lo (1/4:ℝ),
        η/(1+P.positiveCount) < normalizedScalarGap P (normalizedCoefficient z)) →
      (lo/400)*(P.intervalScalarRatio lo (1/4) - optimalCompetitiveRatio) - L/(m:ℝ) ≤
        (∫ a, empiricalTarget lo (1/4) a ∂P.trainingCoordinateLaw m) - optimalCompetitiveRatio := by
  obtain ⟨K,hK,hdiam⟩ := coefficient_diameter hlo (by linarith : lo ≤ 1/2)
    (show 0 ≤ S+1 by positivity) (half_pos hμ)
  let r := lo/(8*(K+1))
  let A := empiricalCandidateRegretConstant lo (1/4)
  let L := (lo/8)*A*S*(1+S)+S+4/μ^2+9/r
  have hA : 0 < A := empiricalCandidateRegretConstant_positive hlo hl
  have hr : 0 < r := by unfold r; positivity
  have hL : 0 < L := by unfold L; positivity
  let b := lo*η/4
  have hb : 0 < b := by unfold b; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [absorb_at_large_count hb (show 0 ≤ 9/b by positivity)] with m hm
  intro _ n P hc hmin hmax hcount hfloor
  by_cases hs : P.totalFirstMoment ≤ S
  · exact empiricalTarget_near hlo (by norm_num) hl hμ hK.le hdiam P hc hs hmin
  let X := 1+P.positiveCount
  have hx0 : 0 ≤ P.positiveCount := P.tailCount_nonnegative 0
  have hx : 1 ≤ X := le_add_of_nonneg_right hx0
  have hx' : 0 < X := by linarith
  have ht := empiricalTarget_coarse (m:=m) P hc hlo hl (show 0 < b/X by positivity)
  have ha : (1/(b/X))*(9/(m:ℝ)) ≤ b/X := by
    have hu := hm _ hx0 hcount
    change 9/b*X^2/(m:ℝ) ≤ b/X at hu
    have hu' : 9/b*X/(m:ℝ) ≤ 9/b*X^2/(m:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [hx])
        (by positivity)) (by positivity)
    exact (le_of_eq (by field_simp : (1/(b/X))*(9/(m:ℝ)) = 9/b*X/(m:ℝ))).trans (hu'.trans hu)
  have hg := far_ratio_floor P (P.integrable_maximum_of_bounded hc) hmax hlo hl
    (hfloor (lt_of_not_ge hs))
  have hb' : b/X ≤ lo/4*(P.intervalScalarRatio lo (1/4)-optimalCompetitiveRatio) := by
    exact le_trans (le_of_eq (by unfold b; ring : b/X = lo/4*(η/X)))
      (mul_le_mul_of_nonneg_left hg (by positivity))
  linarith only [ht,ha,hb',show 0 ≤ b/X by positivity,show 0 ≤ L/(m:ℝ) by positivity]

end ProphetSecretary.FixedHorizon
