import ProphetSecretary.Analysis.RationalDenominator
import ProphetSecretary.Analysis.SixSampleEstimator

/-!
# Common denominators through six-copy recursion

The scaled payoff condition expresses the piecewise affine update after
its factor `1/24` has been included. A common denominator is reused across
sums; only the depth increases its exponent.
-/

open scoped BigOperators
namespace ProphetSecretary.Analysis

/-- Each averaging or affine-correction level adds one power of the
common denominator, independently of the number of recursive branches. -/
theorem sixSampleEstimate_denominator {State Seed Transition : Type*}
    (P : MultilevelRecursion State Seed Transition ℚ) (G : ℕ→State→Prop) (R D : ℕ)
    (hSix : 6∣D)
    (hBase : ∀ r x,r≤R → G r x →
      DenominatorDivides (P.emptyValue x) D ∧ DenominatorDivides (P.offset x) D)
    (hPay : ∀ r x s a A,r≤R → G r x → DenominatorDivides a (D^A) →
      DenominatorDivides ((1/24:ℚ)*P.payoff x (P.sample x s) a) (D^(A+1)))
    (hLower : ∀ r j x,j≤r → G r x → G j x)
    (hChild : ∀ r x s j,r≤R → G r x → P.isEmpty x=false → j<r → G j (P.child x (P.sample x s)))
    (r : ℕ) (hr : r≤R) (x : State) (hx : G r x) (t : SixSampleTree Seed r) :
    DenominatorDivides (sixSampleEstimate P r x t) (D^(r+1)) := by
  have hCoeff : DenominatorDivides (1/6:ℚ) D := by
    simpa only [one_div,Nat.cast_ofNat] using (denominatorDivides_inv_nat 6).mono hSix
  induction t generalizing x with
  | zero =>
    simp only [sixSampleEstimate,Nat.zero_add,pow_one]
    split_ifs
    · exact (hBase 0 x hr hx).1
    · exact (hBase 0 x hr hx).2
  | one s =>
    cases he : P.isEmpty x
    · simp only [sixSampleEstimate,he,Bool.false_eq_true,if_false]
      rw [Finset.mul_sum]
      apply ((hBase 1 x hr hx).2.lift_power 1).add
      apply denominatorDivides_sum
      intro j _
      have hc := hChild 1 x (s j) 0 hr hx he (by decide)
      have hb := hBase 0 (P.child x (P.sample x (s j))) (by omega) hc
      apply hPay 1 x (s j) _ 1 hr hx
      simp only [pow_one]
      split_ifs
      · exact hb.1
      · exact hb.2
    · rw [sixSampleEstimate,if_pos he]
      exact (hBase 1 x hr hx).1.lift_power 1
  | @step r previous sample upper lower hPrev hUpper hLowerTree =>
    cases he : P.isEmpty x
    · simp only [sixSampleEstimate,he,Bool.false_eq_true,if_false]
      have hP : DenominatorDivides ((1/6:ℚ)*∑ j : Fin 6,sixSampleEstimate P (r+1) x (previous j)) (D^(r+3)) := by
        apply hCoeff.mul_power
        apply denominatorDivides_sum
        intro j _
        exact hPrev j (by omega) x (hLower (r+2) (r+1) x (by omega) hx)
      apply hP.add
      rw [Finset.mul_sum]
      apply denominatorDivides_sum
      intro j _
      rw [mul_sub]
      have hcU := hChild (r+2) x (sample j) (r+1) hr hx he (by omega)
      have hcL := hChild (r+2) x (sample j) r hr hx he (by omega)
      have hU := hUpper j (by omega) (P.child x (P.sample x (sample j))) hcU
      have hL := hLowerTree j (by omega) (P.child x (P.sample x (sample j))) hcL
      have hUp := hPay (r+2) x (sample j) _ (r+2) hr hx hU
      have hLow := (hPay (r+2) x (sample j) _ (r+1) hr hx hL).mono
        (pow_dvd_pow D (by omega : r+1+1≤r+3))
      exact hUp.sub hLow
    · rw [sixSampleEstimate,if_pos he]
      exact (hBase (r+2) x hr hx).1.lift_power (r+2)

end ProphetSecretary.Analysis
