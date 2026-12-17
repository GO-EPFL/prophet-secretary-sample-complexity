import ProphetSecretary.FixedHorizon.JackpotConditional
import ProphetSecretary.FixedHorizon.JackpotCausal

/-! # Conditioning the actual reached-action comparison on every past dummy clock -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

lemma compensatedRing_bound {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hts : t ≤ s) (hs : s ≤ 1) (x : ℝ) : |compensatedRing t s x| ≤ 3 := by
  have h₁ : |centeredRing t x| ≤ 1 := by
    unfold centeredRing
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |centeredRing s x| ≤ 1 := by
    unfold centeredRing
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |(s-t)/(1-t)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr ht1.le))]
    exact (div_le_one (sub_pos.mpr ht1)).mpr (by linarith)
  unfold compensatedRing
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hx := mul_le_mul h₃ h₁ (abs_nonneg _) zero_le_one
  have h := abs_sub (centeredRing t x) (centeredRing s x)
  linarith only [h, hx, h₁, h₂]

lemma centeredRing_sum (hN : 0 < N) (z : Fin N → ℝ) (t : ℝ) :
    (∑ j, centeredRing t (z j)) / N = empiricalCDF z t - t := by
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [centeredRing, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn, empiricalCDF]

/-- At a fixed original candidate i, condition on the full original trajectory
and a policy seed. The reference suffix ends at s. Replacing one unobserved
extra clock isolates the factor (s−uᵢ)/(1−uᵢ) in the discrepancy gain. -/
theorem reachedActionGap_compensated (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (v u : Fin n → ℝ) (i : Fin n) (b : Bool) (hN : 0 < N) {s : ℝ}
    (ht0 : 0 ≤ u i) (ht1 : u i < 1) (hts : u i ≤ s) (hs : s ≤ 1) :
    (∫ ω, reachedActionGap π r v u i b ω *
      ((empiricalCDF ω (u i) - u i) - (empiricalCDF ω s - s) -
      ((s - u i) / (1 - u i)) * (empiricalCDF ω (u i) - u i)) ∂Instance.clocksLaw N) = 0 := by
  let g := reachedActionGap π r v u i b
  have hg := reachedActionGap_measurable π r v u i b
  let F := fun j : Fin N => fun ω : Fin N → ℝ => g ω * compensatedRing (u i) s (ω j)
  have hi (j : Fin N) : Integrable (F j) (Instance.clocksLaw N) := by
    apply Integrable.of_bound
      (hg.mul ((compensatedRing_measurable (u i) s).comp
        (measurable_pi_apply j))).aestronglyMeasurable 3
    refine Eventually.of_forall fun ω => ?_
    change ‖g ω * compensatedRing (u i) s (ω j)‖ ≤ 3
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (reachedActionGap_abs π r v u i b ω)
      (compensatedRing_bound ht0 ht1 hts hs (ω j)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hmean (j : Fin N) : (∫ ω, F j ω ∂Instance.clocksLaw N) = 0 :=
    compensatedRing_test j ht0 ht1 hts hs g hg (hi j)
      (fun ω _ hx => reachedActionGap_update π r v u i b ω j hx.le ht1.le)
  have hsum : (∫ ω, (∑ j, F j ω) / N ∂Instance.clocksLaw N) = 0 := by
    rw [integral_div, integral_finsetSum _ (fun j _ => hi j)]
    simp only [hmean,Finset.sum_const_zero,zero_div]
  rw [← hsum]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rw [← centeredRing_sum hN ω (u i), ← centeredRing_sum hN ω s]
  simp only [F, compensatedRing, ← Finset.mul_sum, Finset.sum_sub_distrib]
  unfold g
  ring

end ProphetSecretary.FixedHorizon
