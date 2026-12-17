import ProphetSecretary.FixedHorizon.Budget
import ProphetSecretary.Model.TrainingZeroSimulation
import ProphetSecretary.FixedHorizon.JackpotRate

/-!
# Horizon monotonicity and the two accuracy regimes

Zero padding preserves the pathwise training budget. The scale function below
has a separate clause at zero because division by zero in Lean returns zero.
-/
open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n m k : ℕ} {ε δ : ℝ}

theorem feasible_of_le_horizon (hnm : n ≤ m) (h : feasible m ε k) :
    feasible n ε k := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨L, hL⟩ := h
  exact ⟨L.removeZeros, L.removeZeros_guarantees hL⟩

theorem budget_mono_horizon (h : n ≤ m) : budget n ε ≤ budget m ε := by
  apply le_sInf
  rintro _ ⟨j, hj, rfl⟩
  exact budget_le (feasible_of_le_horizon h hj)

/-- A finite budget can always be used at the same horizon with more error. -/
theorem budget_toNat_le (h : feasible n ε k) : (budget n ε).toNat ≤ k :=
  ENat.toNat_le_of_le_coe (budget_le h)

theorem fixed_le_uniform (n : ℕ) (ε : ℝ) : budget n ε ≤ sampleComplexity ε := by
  apply le_sInf
  rintro _ ⟨j, hj, rfl⟩
  exact budget_le (feasible_of_uniform hj)

noncomputable def rate (n : ℕ) (ε : ℝ) : ℝ :=
  if ε = 0 then (n : ℝ) else min (n : ℝ) (1/ε)

lemma rate_zero (n : ℕ) : rate n 0 = (n : ℝ) := if_pos rfl

lemma rate_pos (hn : 0 < n) (hε : 0 ≤ ε) : 0 < rate n ε := by
  unfold rate
  split
  · exact Nat.cast_pos.mpr hn
  · next h =>
      exact lt_min (Nat.cast_pos.mpr hn) (one_div_pos.mpr (lt_of_le_of_ne hε (Ne.symm h)))

/-- The positive margin learner suffices at zero. At positive error one
may also use any feasible uniform budget. -/
theorem upper_from_two_budgets {K : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hfixed : feasible n (-δ) k) (hk : (k:ℝ) ≤ K*n)
    (huniform : 0 < ε → ∃ j, FeasibleBudget ε j ∧ (j:ℝ) ≤ K/ε) :
    budget n ε < ⊤ ∧ ((budget n ε).toNat : ℝ) ≤ K * rate n ε := by
  have h := feasible_mono_error hfixed ((neg_nonpos.mpr hδ).trans hε)
  have hn : ((budget n ε).toNat : ℝ) ≤ K*n := (Nat.cast_le.mpr (budget_toNat_le h)).trans hk
  refine ⟨(budget_attained ⟨k,h⟩).1, ?_⟩
  unfold rate
  split
  · exact hn
  · next he =>
      obtain ⟨j,hj,hj'⟩ := huniform (lt_of_le_of_ne hε (Ne.symm he))
      have h' : ((budget n ε).toNat : ℝ) ≤ K/ε :=
        (Nat.cast_le.mpr (budget_toNat_le (feasible_of_uniform (n := n) hj))).trans hj'
      rw [mul_min_of_nonneg _ _ hK, ← mul_div_assoc, mul_one]
      exact le_min hn h'

/-- End of the lower-bound argument, with the finite experiment inequality
required of every feasible learner. -/
theorem lower_from_test {d A B C J : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hJ : 0 < J) :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 ≤ ε →
      ε + 1 / (n:ℝ) ≤ ε₀ → (∃ j, feasible n ε j) →
      (∀ (k : ℕ) (L : Learner n k), L.Guarantees (optimalCompetitiveRatio - ε) →
        ∀ t : ℝ, 0 < t → t ≤ 1/4 →
          d * t ≤ J * (ε + 1 / (n:ℝ)) + A * (k:ℝ) * t^2 +
            B * t^(4/3:ℝ) + C * t^2) →
      a * rate n ε ≤ ((budget n ε).toNat : ℝ) := by
  obtain ⟨a, ε₀, ha, hε₀, htest⟩ := jackpot_fixed_rate hd hA hB hC hJ
  refine ⟨a/2, ε₀, by positivity, hε₀, ?_⟩
  intro n ε hn hε hsmall hfinite hbinary
  obtain ⟨L,hL⟩ := (budget_attained hfinite).2
  have h := htest n _ ε hn hε hsmall (hbinary _ L hL)
  unfold rate
  split
  · next he =>
      subst ε
      exact (mul_le_mul_of_nonneg_right (by linarith : a/2 ≤ a) (Nat.cast_nonneg n)).trans
        (jackpot_zero_rate h)
  · next he => exact jackpot_min_rate ha.le (lt_of_le_of_ne hε (Ne.symm he)) (Nat.cast_pos.mpr hn) h

end ProphetSecretary.FixedHorizon
