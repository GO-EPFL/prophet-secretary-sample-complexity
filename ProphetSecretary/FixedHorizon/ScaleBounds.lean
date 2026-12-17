import ProphetSecretary.FixedHorizon.RoundedGain
import ProphetSecretary.FixedHorizon.TargetUniform

/-! # Uniform estimates for the integer sample and displacement scales -/
open Filter Set
namespace ProphetSecretary.FixedHorizon

lemma scale_ratio {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    α^2/4 ≤ (n:ℝ) * (α/root n)^2 ∧ (n:ℝ) * (α/root n)^2 ≤ α^2 ∧
    α/4 ≤ (n:ℝ) * ((α/root n)/root n) := by
  have hr : 0 < root n := by unfold root; positivity
  have h1 := root_sq n
  have h2 := root_sq_upper hn
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    show α/root n/root n = α/(root n)^2 by field_simp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg α)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg α)]
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2 hα.le]

lemma scale_far_absorption {K p A α μ η θ : ℝ}
    (hK : 0 < K) (hp : 0 ≤ p) (hA : 0 < A) (hα : 0 < α)
    (hμ : 0 < μ) (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∀ S L F g d : ℝ,
      0 ≤ S → S ≤ L → L ≤ 2*Real.log (m:ℝ) → (m:ℝ)*d^2 ≤ A*α^2 →
      η/(1+L) ≤ F → η/(1+L) ≤ g →
      (K*(1+S*(1+S)+(1+L))/(m:ℝ) + K*p*S*(1+S)*d^2 ≤ μ/4*F) ∧
      θ*α^2*A ≤ (m:ℝ)*g := by
  let C := 3*K + K*p*α^2*A
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),
    absorb_at_large_count (show 0 < μ/4*η by positivity) hC,
    absorb_at_large_count hη (show 0 ≤ θ*α^2*A by positivity)] with m hm h1 h2
  intro S L F g d hs hsl hl hd hF hg
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hL := hs.trans hsl
  have hB : S*(1+S) ≤ (1+L)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h3 : 1+S*(1+S)+(1+L) ≤ 3*(1+L)^2 := by nlinarith only [hB,hL,sq_nonneg L]
  constructor
  · have hgoal := (h1 L hL hl).trans
      ((le_of_eq (mul_div_assoc (μ/4) η (1+L))).trans
        (mul_le_mul_of_nonneg_left hF (by positivity)))
    refine le_trans ?_ hgoal
    have he : K*p*S*(1+S)*d^2 = (K*p*S*(1+S)*(m:ℝ)*d^2)/(m:ℝ) := by field_simp
    rw [he, ← add_div, div_le_div_iff_of_pos_right hm0]
    have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ K*p*S*(1+S) by positivity)
    have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ K*p*α^2*A by positivity)
    unfold C
    linarith only [hd',hB',mul_le_mul_of_nonneg_left h3 hK.le]
  · have h4 := (div_le_iff₀ hm0).mp ((h2 L hL hl).trans hg)
    have h5 := le_mul_of_one_le_right (show 0 ≤ θ*α^2*A by positivity)
      (show 1 ≤ (1+L)^2 by nlinarith only [sq_nonneg L,hL])
    exact h5.trans (h4.trans_eq (mul_comm _ _))

end ProphetSecretary.FixedHorizon
