import ProphetSecretary.Statistics.BinaryIndependentKeySampler
import ProphetSecretary.Statistics.BinaryPlannerSamplerWork

/-! # Polynomial bit work of independent-key sampling -/

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ArithmeticExpression

variable {n : ℕ}

def binaryKeyTestWork (B : ℕ) : ℕ := 40000*(9*(B+3)+2)^3+10

def binaryIndependentKeyWorkBound (n B : ℕ) : ℕ := 10*(n+1)*(binaryKeyTestWork B+10)

lemma binaryKeyCoinTest_work (p coin : Fin n → BinaryRational) (i : Fin n) (B : ℕ)
    (hp : ∀ j,RationalHeight (p j).value B) (hc : RationalHeight (coin i).value B) :
    (binaryKeyCoinTest p coin i).2≤binaryKeyTestWork B := by
  let U := 9*(B+3)
  let r := countedCanonicalEval p (plannerProbabilityExpression i)
  have hp' (j : Fin n) : RationalHeight (p j).value (B+2) := (hp j).mono (by omega)
  have he := (plannerProbabilityExpression_literals i).mono (show 2≤B+2 by omega)
  have hR : RationalHeight r.1.value U := by
    rw [show r.1.value=eval (fun j => (p j).value) (plannerProbabilityExpression i) from canonicalEval_project _ _]
    have h := eval_rationalHeight _ (B+2) hp' (plannerProbabilityExpression i) he
    simpa only [work_plannerProbabilityExpression,U,Nat.mul_comm] using h
  have hEval : r.2≤9*(3600*(U+2)^3) := by
    have h := countedCanonicalEval_work p (B+2) hp' (plannerProbabilityExpression i) he
    simpa only [work_plannerProbabilityExpression,U,Nat.mul_comm] using h
  have hC := BinaryRational.countedOrderTest_work (coin i) r.1 U
    (hc.mono (by dsimp only [U]; omega)) hR
  change r.2+((coin i).storage.countedLE r.1.storage).2+3≤binaryKeyTestWork B
  change r.2≤9*(3600*(U+2)^3) at hEval
  change _≤40000*(U+2)^3+10
  omega

lemma binaryKeyOrderWork_le (B : ℕ) : 6800*(B+2)^3+5≤binaryKeyTestWork B := by
  have h := Nat.pow_le_pow_left (show B+2≤9*(B+3)+2 by omega) 3
  have hm := Nat.mul_le_mul_left 6800 h
  have hc := Nat.mul_le_mul_right ((9*(B+3)+2)^3) (show 6800≤40000 by decide)
  unfold binaryKeyTestWork
  omega

lemma countedBinaryKeyWinner_work (key : Fin n → BinaryRational) (l : List (Fin n)) (B : ℕ)
    (hkey : ∀ i,RationalHeight (key i).value B) :
    (countedBinaryKeyWinner key l).2≤1+l.length*(binaryKeyTestWork B+5) := by
  induction l with
  | nil => simp [countedBinaryKeyWinner]
  | cons i l ih =>
    unfold countedBinaryKeyWinner
    dsimp only
    split
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rename_i j _
      have h := BinaryRational.countedOrderTest_work (key j) (key i) B (hkey j) (hkey i)
      have hb := binaryKeyOrderWork_le B
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      change (countedBinaryKeyWinner key l).2+((key j).storage.countedLE (key i).storage).2+5≤_
      omega

lemma binaryKeyPredecessorTest_work (key : Fin n → BinaryRational) (i j : Fin n) (B : ℕ)
    (hkey : ∀ j,RationalHeight (key j).value B) :
    (binaryKeyPredecessorTest key i j).2≤binaryKeyTestWork B := by
  unfold binaryKeyPredecessorTest
  split_ifs
  · dsimp only; unfold binaryKeyTestWork; omega
  · have h := BinaryRational.countedOrderTest_work (key i) (key j) B (hkey i) (hkey j)
    have hb := binaryKeyOrderWork_le B
    change ((key i).storage.countedLE (key j).storage).2+3≤_
    omega

theorem countedBinaryIndependentKeySampler_work (p : Fin n → BinaryRational) (l : List (Fin n))
    (s : (Fin n → BinaryRational) × (Fin n → BinaryRational)) (B : ℕ) (hLen : l.length≤n)
    (hp : ∀ i,RationalHeight (p i).value B) (hc : ∀ i,RationalHeight (s.1 i).value B)
    (hk : ∀ i,RationalHeight (s.2 i).value B) :
    (countedBinaryIndependentKeySampler p l s).2≤binaryIndependentKeyWorkBound n B := by
  let T := binaryKeyTestWork B
  let D := countedBinaryFilter (binaryKeyCoinTest p s.1) l
  have hD : D.2≤1+n*(T+3) := (countedBinaryFilter_work _ l T
    (fun i _ => binaryKeyCoinTest_work p s.1 i B hp (hc i))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) 1)
  have hDL : D.1.length≤n := by
    rw [show D.1=l.filter (fun i => (binaryKeyCoinTest p s.1 i).1) from countedBinaryFilter_value _ _]
    exact (List.length_filter_le _ _).trans hLen
  have hW : (countedBinaryKeyWinner s.2 D.1).2≤1+n*(T+5) :=
    (countedBinaryKeyWinner_work s.2 D.1 B hk).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hDL) 1)
  unfold countedBinaryIndependentKeySampler
  dsimp only
  split
  · change D.2+(countedBinaryKeyWinner s.2 D.1).2+2≤_
    unfold binaryIndependentKeyWorkBound
    change _≤10*(n+1)*(T+10)
    nlinarith
  · rename_i i _
    have hB : (countedBinaryFilter (binaryKeyPredecessorTest s.2 i) l).2≤1+n*(T+3) :=
      (countedBinaryFilter_work _ l T (fun j _ => binaryKeyPredecessorTest_work s.2 i j B hk)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) 1)
    change D.2+(countedBinaryKeyWinner s.2 D.1).2+
      (countedBinaryFilter (binaryKeyPredecessorTest s.2 i) l).2+4≤_
    unfold binaryIndependentKeyWorkBound
    change _≤10*(n+1)*(T+10)
    nlinarith

end ProphetSecretary.Statistics
