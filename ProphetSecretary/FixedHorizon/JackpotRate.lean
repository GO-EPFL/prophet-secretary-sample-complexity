import ProphetSecretary.Analysis.DurationLowerScales
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Ring

/-!
# Absorbing the discrepancy, statistical testing, and the horizon cost

The regret allocations below pay for the signed testing payoff, the hidden
duration response, and the error in the empirical clock payoff simultaneously.
All constants are fixed before the horizon, accuracy, and sample budget.
-/

namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Analysis

/-- Combining the signed-test and response bounds leaves one quarter of the
regret to absorb the discrepancy in the augmented experiment. -/
theorem jackpot_binary_upper {out δ r test response M K ζ q b D v t C I J excess : ℝ}
    (k : ℕ) (hr : 0 ≤ r) (hK : 0 ≤ K) (hζ : 0 ≤ ζ) (hq : 0 ≤ q)
    (hD : 0 ≤ D) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hMoment : M ≤ K * (t ^ 2 + r)) (hTest : |test| ≤ ζ * Real.sqrt M)
    (hQuarter : q ^ 4 ≤ r) (hResponse : b - D * q ≤ response)
    (hExpansion : out ≤ δ - r + test - v * t * response + C * t ^ 2)
    (hTraining : ζ ^ 2 ≤ 2 * (k:ℝ) * t ^ 2 * I)
    (hJackpot : excess ≤ r / 4 + J) :
    out + excess ≤ δ + J - v * b * t +
      (K * I) * (k:ℝ) * t ^ 2 + (v * D) ^ (4/3:ℝ) * t ^ (4/3:ℝ) +
      (C + 1/2) * t ^ 2 := by
  have hQ : 0 ≤ t^2 + r := add_nonneg (sq_nonneg t) hr
  have hRoot := Real.sqrt_le_sqrt hMoment
  rw [Real.sqrt_mul hK] at hRoot
  have hMul := mul_le_mul_of_nonneg_left hRoot hζ
  have hAM := two_mul_le_add_sq (ζ * Real.sqrt K) (Real.sqrt (t^2 + r))
  rw [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hQ] at hAM
  have htest' := (le_abs_self test).trans (hTest.trans hMul)
  have htestCost : test ≤ r/2 + (K*I)*(k:ℝ)*t^2 + t^2/2 := by
    nlinarith only [htest', hAM, mul_le_mul_of_nonneg_left hTraining hK]
  have hconj : (4:ℝ).HolderConjugate (4/3:ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnonneg := mul_nonneg hv hD
  have hYoung := Real.young_inequality_of_nonneg hq (mul_nonneg hnonneg ht) hconj
  rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast, Real.mul_rpow hnonneg ht] at hYoung
  have hpow := mul_nonneg (Real.rpow_nonneg hnonneg (4/3:ℝ)) (Real.rpow_nonneg ht (4/3:ℝ))
  have hresp := mul_le_mul_of_nonneg_left hResponse (mul_nonneg hv ht)
  nlinarith only [hExpansion, htestCost, hYoung, hQuarter, hpow, hresp, hJackpot]

/-- The local discrepancy estimate and one-profile likelihood comparison
give a uniform allowance under either sign. -/
lemma jackpot_tilt_cost {J J₀ r t A L N : ℝ} (hN : 0 < N)
    (hbase : J₀ ≤ r / 4 + L / N)
    (htilt : J - J₀ ≤ A * t / Real.sqrt N) :
    J ≤ r / 4 + (L + 1/2) / N + (A ^ 2 / 2) * t ^ 2 := by
  have hs := two_mul_le_add_sq (A * t) (1 / Real.sqrt N)
  rw [div_pow, Real.sq_sqrt hN.le, one_pow] at hs
  have hh : (L + 1/2) / N = L / N + (1/N)/2 := by ring
  rw [hh]
  rw [div_eq_mul_one_div (A * t) (Real.sqrt N)] at htilt
  nlinarith only [hbase, htilt, hs]

/-- The scale includes the finite approximation and the requested accuracy.
At accuracy zero the lower bound is linear in the horizon. -/
theorem jackpot_fixed_rate {d A B C J : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hJ : 0 < J) :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧
      ∀ (n k : ℕ) (ε : ℝ), 0 < n → 0 ≤ ε → ε + 1 / (n:ℝ) ≤ ε₀ →
      (∀ t : ℝ, 0 < t → t ≤ 1/4 →
         d * t ≤ J * (ε + 1 / (n:ℝ)) + A * (k:ℝ) * t^2 +
           B * t^(4/3:ℝ) + C * t^2) →
      a / (ε + 1 / (n:ℝ)) ≤ (k:ℝ) := by
  let scale := 4 * J / d
  have hs : 0 < scale := by unfold scale; positivity
  have hm := durationLowerSampleMass_pos hd hA
  have hr := durationLowerTiltRadius_pos hd hB hC
  refine ⟨durationLowerSampleMass d A / scale, durationLowerTiltRadius d B C / scale,
    div_pos hm hs, div_pos hr hs, ?_⟩
  intro n k ε hn hε hsmall hsignal
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let s := ε + 1/(n:ℝ)
  have hs' : 0 < s := by unfold s; positivity
  let t := scale * s
  have ht : 0 < t := mul_pos hs hs'
  have htr : t ≤ durationLowerTiltRadius d B C := by
    simpa only [t, s, mul_comm] using (le_div_iff₀ hs).mp hsmall
  have hupper := hsignal t ht (htr.trans (min_le_left _ _))
  have hident : d * t = 4 * J * s := by unfold t scale; field_simp
  by_contra! hk
  have hk' := (lt_div_iff₀ hs').mp hk
  have hmass : (k:ℝ) * t ≤ durationLowerSampleMass d A := by
    have hx := (lt_div_iff₀ hs).mp hk'
    unfold t
    nlinarith only [hx]
  have herr := durationLower_errors_le hd hA hB hC ht htr k hmass
  change d * t ≤ J * s + _ + _ + _ at hupper
  nlinarith only [hupper, herr, hident, mul_pos hd ht]

lemma jackpot_min_rate {a ε n k : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hn : 0 < n)
    (hk : a / (ε + 1 / n) ≤ k) : (a / 2) * min n (1/ε) ≤ k := by
  have hm := min_le_left n (1/ε)
  have he := min_le_right n (1/ε)
  have hs : 0 < ε + 1/n := by positivity
  have h1 := (le_div_iff₀ hε).mp he
  have h2 : min n (1/ε) * (1/n) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hn).mpr hm
  apply le_trans _ hk
  apply (le_div_iff₀ hs).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 ha]

lemma jackpot_zero_rate {a n k : ℝ}
    (hk : a / ((0:ℝ) + 1 / n) ≤ k) : a * n ≤ k := by
  simpa only [zero_add, div_div_eq_mul_div, div_one] using hk

end ProphetSecretary.FixedHorizon
