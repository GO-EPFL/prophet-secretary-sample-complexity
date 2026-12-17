import ProphetSecretary.FixedHorizon.CompressionRanks
import ProphetSecretary.Model.FiniteNearCritical
import ProphetSecretary.Model.RankFirstMoment

/-!
# Uniformly bounded total means on a sequence of small-gap instances

For each prescribed budget m we may choose an arbitrarily long input
with gap below 1/m² and use a top segment of mass m. This leaves an
error exponentially small in m and makes the manuscript's first-moment
theorem applicable. No convergence-rate assumption on the horizon of the
original nearly critical sequence is needed.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open Model

theorem exists_bounded_mass_nearCritical :
    ∃ S : ℝ, ∀ᶠ m : ℕ in atTop, ∃ (n : ℕ) (P : Instance n) (w : ℝ),
      (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) ∧ 1/8 ≤ P.expectedMaximum ∧
      w ∈ Icc (1/8:ℝ) (7/8) ∧ normalizedScalarGap P w ≤ 5/(m:ℝ)^2 ∧
      P.totalFirstMoment ≤ S := by
  obtain ⟨η,S,hη,hS⟩ := bounded_firstMoment_rank_near_critical
    (show (0:ℝ)<1/8 by norm_num) (by norm_num)
  refine ⟨S, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10/η))] with m hm hηm
  have hm0 : 0 < (m:ℝ) := by linarith only [hm]
  have her : 1/(m:ℝ)^2 ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hm]
  obtain ⟨n,R,w,hR,hM,hw,hgap⟩ := exists_finite_nearCritical_instance
    (by positivity) her
  have hw' : w ∈ Icc (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ) ≤ 1/8).trans hw.1, hw.2.trans (by norm_num)⟩
  obtain ⟨P,hP,hL,hM',hg⟩ := rank_censor_at_budget R hR hM hw' hm hgap.le
  refine ⟨n,P,w,hP,hM',hw,hg,hS n P w (1-w) hP hw.1 ?_ ?_ ?_⟩
  · linarith only [hw.2]
  · ring
  · have hL0 : 0 ≤ P.positiveCount := P.tailCount_nonnegative 0
    apply hg.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h10 := (div_le_iff₀ hη).mp hηm
    nlinarith only [hL,hm, mul_le_mul_of_nonneg_right h10 hm0.le]

theorem exists_bounded_grouped_nearCritical :
    ∃ S : ℝ, ∀ᶠ m : ℕ in atTop, ∃ (n : ℕ) (P : Instance n) (w : ℝ)
      (g : Fin n → Fin m), (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) ∧
      1/8 ≤ P.expectedMaximum ∧ w ∈ Icc (1/8:ℝ) (7/8) ∧
      normalizedScalarGap P w ≤ 5/(m:ℝ)^2 ∧ P.totalFirstMoment ≤ S ∧
      (compressed P g).expectedMaximum = P.expectedMaximum ∧
      (compressed P g).totalFirstMoment ≤ S ∧
      (∀ j, ∀ᵐ x ∂(compressed P g).law j, x ≤ 1) ∧
      (∑ j, mergeCost (marginalMeans P) g j) ≤ 2*S^2/m := by
  obtain ⟨S,hS⟩ := exists_bounded_mass_nearCritical
  refine ⟨S, ?_⟩
  filter_upwards [hS,eventually_gt_atTop (0:ℕ)] with m h hm
  obtain ⟨n,P,w,hP,hM,hw,hgap,hpm⟩ := h
  obtain ⟨g,hmax,hmean,hcap,hcost⟩ := exists_compressed_instance P hm hP
  refine ⟨n,P,w,g,hP,hM,hw,hgap,hpm,hmax,hmean.trans hpm,hcap,hcost.trans ?_⟩
  have hnn : 0 ≤ P.totalFirstMoment := Finset.sum_nonneg fun i _ => marginalMeans_nonneg P i
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hpm 2)
    (by norm_num)) (Nat.cast_nonneg _)

end ProphetSecretary.FixedHorizon
