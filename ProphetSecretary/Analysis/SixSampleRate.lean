import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The geometric envelope for the six-sample mean-square recurrence -/

namespace ProphetSecretary.Analysis

/-- The two-step recurrence in `alg:mlmc-mse` has the envelope in
`alg:mlmc-rate`. The probability analysis supplies the recurrence. -/
theorem sixSample_mean_square_decay (e : ℕ → ℝ)
    (h₀ : e 0≤1/16) (h₁ : e 1≤1/48)
    (hs : ∀ r, e (r+2)≤e (r+1)/4+e r/48) :
    ∀ r, e r≤(1/3:ℝ)^r/16 := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => simpa using h₀
  | one => norm_num; exact h₁
  | more r ih₀ ih₁ =>
    have hp : 0≤(1/3:ℝ)^r := by positivity
    have h := hs r
    simp only [show r+2=(r+1)+1 from rfl,pow_succ] at ih₁ ⊢
    nlinarith only [h,ih₀,ih₁,hp]

/-- The tree exponent is polynomial in the inverse mean-square scale. -/
theorem sixSample_tree_power (r : ℕ) : (13:ℕ)^(2*r)≤(3:ℕ)^(5*r) := by
  calc
    (13:ℕ)^(2*r) = ((13:ℕ)^2)^r := by rw [pow_mul]
    _ ≤ ((3:ℕ)^5)^r := Nat.pow_le_pow_left (by decide) r
    _ = _ := by rw [pow_mul]

end ProphetSecretary.Analysis
