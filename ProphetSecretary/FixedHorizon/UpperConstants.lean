import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

/-!
# The finite-horizon margins

The constants are chosen in the order used by the statistical argument.
The far case pays for the target reduction with slack in the empirical
ratio. The near case uses the change in reach from the count perturbation.
-/

namespace ProphetSecretary.FixedHorizon

/-- Choose the perturbation scale, mixing probability and target reduction.
The upper bound on the mixing probability can be arbitrarily small. -/
theorem choose_count_parameters {K z cFar cNear pMax : ℝ} (hK : 0 < K)
    (hz : 0 < z) (hFar : 0 < cFar) (hNear : 0 < cNear) (hpMax : 0 < pMax) :
    ∃ α p b : ℝ, 0 < α ∧ 0 < p ∧ p < pMax ∧ p < 1 ∧ 0 < b ∧
      4 * K * p * α ^ 2 < z * b ∧
      4 * b < cFar * α ^ 2 ∧ 4 * b < cNear * p * α := by
  obtain ⟨α, hα, hα'⟩ := exists_between
    (show 0 < z * cNear / (16 * K) by positivity)
  obtain ⟨p, hp, hp'⟩ := exists_between
    (show 0 < min (min pMax 1) (z * cFar / (16 * K)) by positivity)
  obtain ⟨hp1, hp2⟩ := lt_min_iff.mp hp'
  obtain ⟨hp3, hp4⟩ := lt_min_iff.mp hp1
  have hαlim := (lt_div_iff₀ (show 0 < 16 * K by positivity)).mp hα'
  have hplim := (lt_div_iff₀ (show 0 < 16 * K by positivity)).mp hp2
  have hb : 4 * K * p * α ^ 2 / z < min (cFar * α ^ 2 / 4) (cNear * p * α / 4) := by
    apply lt_min
    · rw [div_lt_iff₀ hz]
      linarith only [mul_lt_mul_of_pos_right hplim (pow_pos hα 2)]
    · rw [div_lt_iff₀ hz]
      linarith only [mul_lt_mul_of_pos_right hαlim (mul_pos hp hα)]
  obtain ⟨b, hb1, hb2⟩ := exists_between hb
  obtain ⟨hb3, hb4⟩ := lt_min_iff.mp hb2
  have hb0 : 0 < b := lt_trans (by positivity) hb1
  refine ⟨α, p, b, hα, hp, hp3, hp4, hb0, ?_, ?_, ?_⟩
  · linarith only [(div_lt_iff₀ hz).mp hb1]
  · linarith only [hb3]
  · linarith only [hb4]

/-- Two simultaneous lower bounds after accounting for all statistical errors.
All margins, errors and the gap are multiplied by the horizon here. -/
theorem simultaneous_margins {K z α p b c θ gain g error reward reach : ℝ}
    (hg : 0 ≤ g) (hc : 0 < c)
    (hpay : 4*K*p*α^2 < z*b) (hfar : 4*b < c*θ*α^2)
    (hnear : 4*b < gain*p*α)
    (her : error ≤ z*b/4) (heq : error ≤ b)
    (hr : z*b - error - K*p*α^2 ≤ reward)
    (hq : c*g - b - error ≤ reach)
    (hextra : g ≤ θ*α^2 → c*g - b - error + gain*p*α ≤ reach) :
    z*b/2 ≤ reward ∧ 2*b ≤ reach := by
  refine ⟨by linarith only [hpay, her, hr], ?_⟩
  by_cases h : g ≤ θ * α ^ 2
  · linarith only [hextra h, hnear, heq, mul_nonneg hc.le hg]
  · linarith only [hfar, hq, heq, mul_lt_mul_of_pos_left (lt_of_not_ge h) hc]

/-- A second independent sample block estimates which policy to use. The
response lemma applies on at least half the selected coefficients when
the mean selected gap is no more than half its threshold. -/
theorem localization_probability {x y q : ℝ} (hy : 0 < y)
    (hmean : x ≤ y / 2) (hbad : (1 - q) * y ≤ x) : 1 / 2 ≤ q := by
  apply le_of_mul_le_mul_right _ hy
  linarith

/-- Retaining at least half the positive term after the two errors gives a
uniform gain for every identity, at the scale d / sqrt n. -/
theorem count_gain_scale {s c d q sampling tail D M root : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hd : 0 < d) (hq : 1/2 ≤ q)
    (hM : 0 < M) (hn : 0 < root)
    (hsampling : sampling ≤ s*c*d/8) (htail : tail ≤ s*c*d/8)
    (hcount : s*c*d*q - sampling - tail ≤ 8*M*root*D) :
    (s*c/(32*M)) * d/root ≤ D := by
  have hmain : s*c*d/4 ≤ 8*M*root*D := by
    linarith only [hsampling, htail, hcount,
      mul_le_mul_of_nonneg_left hq (show 0 ≤ s*c*d by positivity)]
  field_simp
  linarith only [hmain]

/-- The cap-excess conversion, including the positive finite-horizon margin. -/
theorem capped_margin_lift {C H m r q excess prophet a : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hm : m ≤ 1) (ha : 0 ≤ a)
    (hexcess : 0 ≤ excess) (hr : C*m+a ≤ r) (hq : C+a ≤ q)
    (hprophet : prophet ≤ H*m+excess) :
    (C+a)*prophet ≤ H*r+q*excess := by
  have ht := mul_le_mul_of_nonneg_left hprophet (add_nonneg hC ha)
  have hr' := mul_le_mul_of_nonneg_left hr hH
  have hq' := mul_le_mul_of_nonneg_right hq hexcess
  have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hH ha)
  linarith only [ht, hr', hq', hm']

end ProphetSecretary.FixedHorizon
