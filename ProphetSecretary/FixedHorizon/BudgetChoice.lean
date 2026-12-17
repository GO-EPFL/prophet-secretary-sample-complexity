import ProphetSecretary.FixedHorizon.ScaleUniform
import ProphetSecretary.Analysis.PolynomialWorkBound

/-! # Choosing a program using the horizon and the allowed loss

The comparison uses no division by the allowed loss. On the uniform
branch the search for a sufficient sample budget ends after O(n) tests.
-/
open Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Analysis

noncomputable section

def chosenBlock (A N R m₀ : ℕ) (D : ℝ) (n : ℕ) (ε : ℝ) :=
  if (n:ℝ)*ε ≤ 1 then A*(n+N) else (uniformScan m₀ (R*n) D ε).1

def searchWork (R m₀ : ℕ) (D : ℝ) (n : ℕ) (ε : ℝ) :=
  if (n:ℝ)*ε ≤ 1 then 8 else 8+(uniformScan m₀ (R*n) D ε).2

lemma search_le (R m₀ : ℕ) (D : ℝ) (n : ℕ) (ε : ℝ) :
    searchWork R m₀ D n ε ≤ 10+4*(R*n) := by
  unfold searchWork
  split
  · omega
  · have h := uniformScan_work m₀ (R*n) D ε
    omega

lemma rate_linear {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h : (n:ℝ)*ε ≤ 1) :
    rate n ε = (n:ℝ) := by
  unfold rate
  split
  · rfl
  · next he => exact min_eq_left ((le_div_iff₀ (lt_of_le_of_ne hε (Ne.symm he))).mpr h)

lemma rate_inverse {n : ℕ} {ε : ℝ} (h : 1 < (n:ℝ)*ε) :
    0 < ε ∧ rate n ε = 1/ε := by
  have he := pos_of_mul_pos_right (zero_lt_one.trans h) (Nat.cast_nonneg n)
  exact ⟨he,by rw [rate, if_neg he.ne',min_eq_right ((div_le_iff₀ he).mpr h.le)]⟩

def envelope (A N R C k U j n : ℕ) :=
  10+4*(R*n) + C*(n+N+A*(n+N)+2)^k + U*(n+R*n+2)^j

lemma envelope_polynomial (A N R C k U j : ℕ) :
    ∃ B q : ℕ, ∀ n : ℕ, envelope A N R C k U j n ≤ B*(n+2)^q := by
  let size := fun n : ℕ => n+2
  have hsize (n : ℕ) : 0 < size n := by unfold size; omega
  have hn : HasPolynomialWorkBound size (fun n => n) :=
    (HasPolynomialWorkBound.size size).of_le (by intro n; unfold size; omega)
  let const := HasPolynomialWorkBound.const size
  have hN := HasPolynomialWorkBound.add hsize hn (const N)
  have hR := (const R).mul hn
  have h1 := HasPolynomialWorkBound.add hsize (const 10) ((const 4).mul hR)
  have h2 := (const C).mul ((HasPolynomialWorkBound.add hsize
    (HasPolynomialWorkBound.add hsize hN ((const A).mul hN)) (const 2)).pow k)
  have h3 := (const U).mul ((HasPolynomialWorkBound.add hsize
    (HasPolynomialWorkBound.add hsize hn hR) (const 2)).pow j)
  exact HasPolynomialWorkBound.add hsize (HasPolynomialWorkBound.add hsize h1 h2) h3

lemma linear_budget_le {n : ℕ} (hn : 0 < n) (A N : ℕ) :
    3*((A*(n+N):ℕ):ℝ) ≤ (3*(A:ℝ)*(1+N))*n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hn' (show 0 ≤ (A:ℝ)*N by positivity)]

end
end ProphetSecretary.FixedHorizon
