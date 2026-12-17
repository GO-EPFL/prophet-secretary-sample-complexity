import ProphetSecretary.FixedHorizon.BudgetChoice

/-! # The accuracy and horizon regimes share a single polynomial bound -/
open Set
namespace ProphetSecretary.FixedHorizon
noncomputable section

/-- The two program costs are bounded by the same polynomial in n.
The scan cost is added only once. -/
theorem program_choice (A N C k : ℕ) :
    ∃ (R m₀ U j : ℕ) (D B : ℝ) (W q : ℕ), 0 < B ∧
    ∀ (n : ℕ) (ε : ℝ), 0 < n → ε ∈ Icc (0:ℝ) 1 →
      let m := chosenBlock A N R m₀ D n ε
      let work := searchWork R m₀ D n ε
      3*(m:ℝ) ≤ B*rate n ε ∧
      (if (n:ℝ)*ε ≤ 1 then
        m = A*(n+N) ∧ work + C*(n+N+m+2)^k ≤ W*(n+2)^q
       else
        UniformProgram n m U j ε ∧ work + U*(n+m+2)^j ≤ W*(n+2)^q) := by
  obtain ⟨B,D,m₀,U,j,hD,hB,_,_,hscan⟩ := uniform_program
  obtain ⟨R,hR⟩ := exists_nat_gt (max D (m₀:ℝ))
  obtain ⟨W,q,hpoly⟩ := envelope_polynomial A N R C k U j
  let K := max (3*(A:ℝ)*(1+N)) B
  refine ⟨R,m₀,U,j,D,K,W,q,hB.trans_le (le_max_right _ _),?_⟩
  intro n ε hn hε
  have hs := search_le R m₀ D n ε
  have ht := hpoly n
  unfold envelope at ht
  dsimp only
  split
  · next h =>
    rw [chosenBlock, if_pos h, rate_linear hε.1 h]
    exact ⟨(linear_budget_le hn A N).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Nat.cast_nonneg n)),rfl,by omega⟩
  · next h =>
    obtain ⟨he,hr⟩ := rate_inverse (not_le.mp h)
    have hR' : D < (R:ℝ) := (le_max_left _ _).trans_lt hR
    have hm : m₀ ≤ R*n := by
      have hl : (m₀:ℝ) ≤ R := (le_max_right _ _).trans hR.le
      exact (Nat.cast_le.mp hl).trans (Nat.le_mul_of_pos_right R hn)
    have hbound : D ≤ ((R*n:ℕ):ℝ)*ε := by
      rw [Nat.cast_mul,mul_assoc]
      exact hR'.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg R) (le_of_not_ge h))
    obtain ⟨_,hsize,hsample,_,hprog⟩ := hscan n (R*n) ε hn ⟨he,hε.2⟩ hm hbound
    rw [chosenBlock,if_neg h,hr,mul_one_div]
    refine ⟨hsample.trans (div_le_div_of_nonneg_right (le_max_right _ _) he.le),hprog,?_⟩
    have hw := Nat.mul_le_mul_left U (Nat.pow_le_pow_left
      (show n+(uniformScan m₀ (R*n) D ε).1+2 ≤ n+R*n+2 by omega) j)
    omega

end
end ProphetSecretary.FixedHorizon
