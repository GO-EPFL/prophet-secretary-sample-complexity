import ProphetSecretary.FixedHorizon.Lower
import ProphetSecretary.FixedHorizon.StrictHalf
import ProphetSecretary.FixedHorizon.NoSamples

/-! # Uniform constants down to the two-variable problem -/
open Filter Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

/-- Every feasible budget has the stated lower bound. The zero-error case
is included, independently of the existence of a learner at that target. -/
theorem lower_all_horizons :
    ∃ a B ε₀ : ℝ, 0 < a ∧ 0 < B ∧ 0 < ε₀ ∧ ∀ n : ℕ, 2 ≤ n →
      (0 ≤ horizonRatio n - optimalCompetitiveRatio ∧
        horizonRatio n - optimalCompetitiveRatio ≤ B/(n:ℝ)) ∧
      ∀ ε ∈ Icc (0:ℝ) ε₀, ∀ k : ℕ, feasible n ε k → a * rate n ε ≤ (k:ℝ) := by
  obtain ⟨a,B,e,ha,hB,he,hmain⟩ := fixed_horizon_lower
  obtain ⟨m,hm⟩ := eventually_atTop.mp hmain
  let M := (m:ℝ)+1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨min a (1/M),max B M,min e (1/200),lt_min ha (by positivity),
    hB.trans_le (le_max_left _ _),lt_min he (by norm_num),?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  by_cases h : m ≤ n
  · refine ⟨⟨(hm n h).1.1, (hm n h).1.2.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hnr.le)⟩,?_⟩
    intro ε hε k hk
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (rate_pos hn0 hε.1).le).trans
      ((hm n h).2 ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ k hk)
  have hnM : (n:ℝ) ≤ M := by
    have hh : (n:ℝ) ≤ m := Nat.cast_le.mpr (le_of_not_ge h)
    unfold M
    linarith
  refine ⟨⟨sub_nonneg.mpr (global_le_horizon hn0),?_⟩,?_⟩
  · have hu := (sub_le_self (horizonRatio n) optimalCompetitiveRatio_nonnegative).trans
      (horizon_le_one hn0)
    exact hu.trans ((one_le_div hnr).mpr (hnM.trans (le_max_right _ _)))
  intro ε hε k hk
  have hk1 : 1 ≤ k := by
    by_contra! hzero
    have heq : k = 0 := by omega
    subst k
    obtain ⟨L,hL⟩ := hk
    linarith only [no_samples_le_half hn L hL, strict_ratio_lower,
      hε.2.trans (min_le_right _ _)]
  have hrate : rate n ε ≤ M := by
    unfold rate
    split
    · exact hnM
    · exact (min_le_left _ _).trans hnM
  have h1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
  exact (mul_le_mul (min_le_right _ _) hrate (rate_pos hn0 hε.1).le
    (one_div_pos.mpr hM).le).trans ((one_div_mul_cancel hM.ne').le.trans h1)

end ProphetSecretary.FixedHorizon
