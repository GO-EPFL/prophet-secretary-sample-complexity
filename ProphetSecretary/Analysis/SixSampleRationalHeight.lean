import ProphetSecretary.Analysis.RationalHeight
import ProphetSecretary.Analysis.SixSampleEstimator

/-! # Rational representation size through six-sample trees -/

open scoped BigOperators

namespace ProphetSecretary.Analysis

lemma rationalHeight_sixth : RationalHeight (1/6:ℚ) 3 :=
  rationalHeight_one.div (rationalHeight_natCast 6 3 (by decide))
lemma rationalHeight_twentyFourth : RationalHeight (1/24:ℚ) 5 :=
  rationalHeight_one.div (rationalHeight_natCast 24 5 (by decide))

/-- Height grows additively with each arithmetic subtree. The invariant
allows a child horizon to accumulate one additional grid fraction. -/
theorem sixSampleEstimate_rationalHeight {State Seed Transition : Type*}
    (D : MultilevelRecursion State Seed Transition ℚ) (G : ℕ → State → Prop) (R B : ℕ)
    (hBase : ∀ r x,r≤R → G r x → RationalHeight (D.emptyValue x) B ∧ RationalHeight (D.offset x) B)
    (hPay : ∀ r x s a A,r≤R → G r x → RationalHeight a A →
      RationalHeight (D.payoff x (D.sample x s) a) (B+A))
    (hLower : ∀ r j x,j≤r → G r x → G j x)
    (hChild : ∀ r x s j,r≤R → G r x → D.isEmpty x=false → j<r → G j (D.child x (D.sample x s)))
    (r : ℕ) (hr : r≤R) (x : State) (hx : G r x) (t : SixSampleTree Seed r) :
    RationalHeight (sixSampleEstimate D r x t) (64*(B+1)*sixSampleTreeWork r t) := by
  let C := 64*(B+1)
  change RationalHeight (sixSampleEstimate D r x t) (C*sixSampleTreeWork r t)
  induction t generalizing x with
  | zero =>
    simp only [sixSampleEstimate,sixSampleTreeWork,mul_one]
    split_ifs
    · exact (hBase 0 x hr hx).1.mono (by dsimp only [C]; omega)
    · exact (hBase 0 x hr hx).2.mono (by dsimp only [C]; omega)
  | one s =>
    cases he : D.isEmpty x
    · have hPayoff (j : Fin 6) : RationalHeight
          (D.payoff x (D.sample x (s j))
            (if D.isEmpty (D.child x (D.sample x (s j))) then D.emptyValue (D.child x (D.sample x (s j)))
              else D.offset (D.child x (D.sample x (s j))))) (2*B) := by
        have hc := hChild 1 x (s j) 0 hr hx he (by decide)
        have hq := hBase 0 (D.child x (D.sample x (s j))) (by omega) hc
        have hWait : RationalHeight
            (if D.isEmpty (D.child x (D.sample x (s j))) then D.emptyValue (D.child x (D.sample x (s j)))
              else D.offset (D.child x (D.sample x (s j)))) B := by
          split_ifs <;> first | exact hq.1 | exact hq.2
        simpa only [two_mul] using hPay 1 x (s j) _ B hr hx hWait
      have hSum := rationalHeight_sum Finset.univ _ (fun _ : Fin 6 => 2*B) (fun j _ => hPayoff j)
      have hRaw := (hBase 1 x hr hx).2.add (rationalHeight_twentyFourth.mul hSum)
      simp only [sixSampleEstimate,he,Bool.false_eq_true,if_false,sixSampleTreeWork]
      exact hRaw.mono (by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
        dsimp only [C]
        omega)
    · rw [sixSampleEstimate,if_pos he]
      exact (hBase 1 x hr hx).1.mono (by simp only [sixSampleTreeWork]; dsimp only [C]; omega)
  | @step r p s u l hp hu hl =>
    cases he : D.isEmpty x
    · have hP (j : Fin 6) := hp j (by omega) x (hLower (r+2) (r+1) x (by omega) hx)
      have hU (j : Fin 6) := hu j (by omega) (D.child x (D.sample x (s j)))
        (hChild (r+2) x (s j) (r+1) hr hx he (by omega))
      have hL (j : Fin 6) := hl j (by omega) (D.child x (D.sample x (s j)))
        (hChild (r+2) x (s j) r hr hx he (by omega))
      have hDiff (j : Fin 6) :=
        (hPay (r+2) x (s j) _ _ hr hx (hU j)).sub (hPay (r+2) x (s j) _ _ hr hx (hL j))
      have hSumP := rationalHeight_sum Finset.univ _ _ (fun j _ => hP j)
      have hSumD := rationalHeight_sum Finset.univ _ _ (fun j _ => hDiff j)
      have hRaw := (rationalHeight_sixth.mul hSumP).add (rationalHeight_twentyFourth.mul hSumD)
      simp only [sixSampleEstimate,he,Bool.false_eq_true,if_false]
      exact hRaw.mono (by
        simp only [sixSampleTreeWork,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,Nat.mul_add,Nat.mul_one]
        dsimp only [C]
        omega)
    · rw [sixSampleEstimate,if_pos he]
      exact (hBase (r+2) x hr hx).1.mono (by
        simp only [sixSampleTreeWork,Nat.mul_add]
        dsimp only [C]
        omega)

end ProphetSecretary.Analysis
