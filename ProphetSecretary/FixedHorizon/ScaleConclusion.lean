import ProphetSecretary.FixedHorizon.AllHorizons
import ProphetSecretary.Statistics.DiscreteFairGlobalUpper

/-! # From an eventual positive margin to both sharp all-horizon estimates -/
open Filter Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics

theorem extend_linear_margin {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, feasible n (-(a/n)) k ∧ (k:ℝ) ≤ A*n) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ n : ℕ, 0 < n →
      ∃ k : ℕ, feasible n (-(b/n)) k ∧ (k:ℝ) ≤ B*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (0 : ℕ)))
  have hN0 := (hN N le_rfl).2
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN0
  have hNr := Nat.cast_pos (α:=ℝ) |>.mpr hN0
  refine ⟨A*N,a/N,by positivity,by positivity,?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnr := Nat.cast_pos (α:=ℝ) |>.mpr hn
  by_cases hle : N ≤ n
  · obtain ⟨k,hk,hk'⟩ := (hN n hle).1
    exact ⟨k,feasible_mono_error hk (neg_le_neg (div_le_div_of_nonneg_right
      (div_le_self ha.le hN1) hnr.le)),hk'.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hA.le hN1) hnr.le)⟩
  obtain ⟨k,hk,hk'⟩ := (hN N le_rfl).1
  exact ⟨k,feasible_mono_error (feasible_of_le_horizon (le_of_not_ge hle) hk)
    (neg_le_neg (div_le_self (by positivity) hn1)),
    hk'.trans (le_mul_of_one_le_right (by positivity) hn1)⟩

/-- This reduction only requires the eventual positive-margin guarantee.
The full-information comparison, all small horizons, the zero-error endpoint
and the minimum over the two available sample budgets are resolved here. -/
theorem matching_of_linear_margin {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, feasible n (-(a/n)) k ∧ (k:ℝ) ≤ A*n) :
    ∃ c K ε₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < ε₀ ∧ ∀ n : ℕ, 2 ≤ n →
      (c/n ≤ horizonRatio n - optimalCompetitiveRatio ∧
        horizonRatio n - optimalCompetitiveRatio ≤ K/n) ∧
      ∀ ε ∈ Icc (0:ℝ) ε₀,
        budget n ε < ⊤ ∧ feasible n ε (budget n ε).toNat ∧
        c * rate n ε ≤ ((budget n ε).toNat:ℝ) ∧
        ((budget n ε).toNat:ℝ) ≤ K * rate n ε := by
  obtain ⟨B,b,hB,hb,hupper⟩ := extend_linear_margin hA ha h
  obtain ⟨d,D,e,hd,_,he,hlower⟩ := lower_all_horizons
  obtain ⟨U,_,huniform⟩ := SharedPilot.fair_epsilon_sample_upper
  let K := max B (max D (max (U+1) b))
  have hBK : B ≤ K := le_max_left _ _
  have hDK : D ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hUK : U+1 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hbK : b ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨min b d,K,min e (1/2),lt_min hb hd,(min_le_left _ _).trans hbK,
    lt_min he (by norm_num),?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  obtain ⟨k,hk,hk'⟩ := hupper n hn0
  have hlow := hlower n hn
  refine ⟨⟨(div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans
    (fixed_margin_le_horizon hn0 hk),hlow.1.2.trans (div_le_div_of_nonneg_right hDK
    (Nat.cast_nonneg n))⟩,?_⟩
  intro ε hε
  have he1 : ε < 1 := lt_of_le_of_lt (hε.2.trans (min_le_right _ _)) (by norm_num)
  have hj : 0 < ε → ∃ j, FeasibleBudget ε j ∧ (j:ℝ) ≤ K/ε := by
    intro hε0
    obtain ⟨hf,_,hf'⟩ := huniform ε hε0
    exact ⟨_,hf,(hf' he1).trans (div_le_div_of_nonneg_right hUK hε0.le)⟩
  have hmain := upper_from_two_budgets (hB.le.trans hBK) hε.1
    (show 0 ≤ b/(n:ℝ) by positivity) hk
    (hk'.trans (mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg n))) hj
  have hf := (budget_attained (n:=n) (ε:=ε)
    ⟨k,feasible_mono_error hk ((neg_nonpos.mpr (by positivity)).trans hε.1)⟩).2
  exact ⟨hmain.1,hf,(mul_le_mul_of_nonneg_right (min_le_right _ _) (rate_pos hn0 hε.1).le).trans
    (hlow.2 ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ _ hf),hmain.2⟩


theorem matching_of_linear
    (hlin : ∃ (A : ℕ) (a : ℝ), 0 < A ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      feasible n (-(a/n)) (3*(A*n))) :
    ∃ c K ε₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < ε₀ ∧ ∀ n : ℕ, 2 ≤ n →
      (c/n ≤ horizonRatio n - optimalCompetitiveRatio ∧
        horizonRatio n - optimalCompetitiveRatio ≤ K/n) ∧
      ∀ ε ∈ Icc (0:ℝ) ε₀,
        budget n ε < ⊤ ∧ feasible n ε (budget n ε).toNat ∧
        c * rate n ε ≤ ((budget n ε).toNat:ℝ) ∧
        ((budget n ε).toNat:ℝ) ≤ K * rate n ε := by
  obtain ⟨A,a,hA,ha,h⟩ := hlin
  apply matching_of_linear_margin (show 0 < 3*(A:ℝ) by positivity) ha
  filter_upwards [h] with n hn
  exact ⟨_,hn,by push_cast; exact le_of_eq (by ring)⟩

end ProphetSecretary.FixedHorizon
