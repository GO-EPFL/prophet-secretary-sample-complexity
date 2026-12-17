import ProphetSecretary.Statistics.IndependentKeySamplerWork
import ProphetSecretary.Statistics.BinaryPlannerSampler
import ProphetSecretary.Analysis.CanonicalExpression

/-! # Independent-key sampling with executed binary comparisons -/

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ArithmeticExpression

variable {n : ℕ}

def binaryKeyCoinTest (p coin : Fin n → BinaryRational) (i : Fin n) : Bool × ℕ :=
  let r := countedCanonicalEval p (plannerProbabilityExpression i)
  let q := (coin i).storage.countedLE r.1.storage
  (q.1,r.2+q.2+3)

lemma binaryKeyCoinTest_value (p coin : Fin n → BinaryRational) (i : Fin n) :
    (binaryKeyCoinTest p coin i).1=decide (coin i≤4*p i/(1+4*p i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [binaryKeyCoinTest,decide_eq_true_eq]
  have h := BinaryFraction.countedLE_correct (coin i).storage
    (countedCanonicalEval p (plannerProbabilityExpression i)).1.storage
    (BinaryRational.storage_denominator_pos _) (BinaryRational.storage_denominator_pos _)
  have he : (countedCanonicalEval p (plannerProbabilityExpression i)).1=4*p i/(1+4*p i) := by
    rw [countedCanonicalEval_value]
    simp only [plannerProbabilityExpression,eval,Int.cast_one,Int.cast_ofNat]
  rw [he] at h
  exact h

def countedBinaryKeyWinner (key : Fin n → BinaryRational) : List (Fin n) → Option (Fin n) × ℕ
  | [] => (none,1)
  | i::l =>
    let q := countedBinaryKeyWinner key l
    match q.1 with
    | none => (some i,q.2+3)
    | some j =>
      let c := (key j).storage.countedLE (key i).storage
      (if c.1 then some i else some j,q.2+c.2+5)

lemma countedBinaryKeyWinner_value (key : Fin n → BinaryRational) (l : List (Fin n)) :
    (countedBinaryKeyWinner key l).1=keyWinnerList key l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [countedBinaryKeyWinner,keyWinnerList]
    rw [ih]
    cases keyWinnerList key l with
    | none => rfl
    | some j =>
      have h := BinaryFraction.countedLE_correct (key j).storage (key i).storage
        (BinaryRational.storage_denominator_pos _) (BinaryRational.storage_denominator_pos _)
      by_cases hj : key j≤key i
      · simp only [if_pos hj,if_pos (h.mpr hj)]
      · simp only [if_neg hj,if_neg (mt h.mp hj)]

def binaryKeyPredecessorTest (key : Fin n → BinaryRational) (i j : Fin n) : Bool × ℕ :=
  if j=i then (false,1) else
    let q := (key i).storage.countedLE (key j).storage
    (!q.1,q.2+3)

lemma binaryKeyPredecessorTest_value (key : Fin n → BinaryRational) (i j : Fin n) :
    (binaryKeyPredecessorTest key i j).1=decide (j≠i ∧ key j<key i) := by
  by_cases hji : j=i
  · simp [binaryKeyPredecessorTest,hji]
  · unfold binaryKeyPredecessorTest
    rw [if_neg hji]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true_eq_eq_false,decide_eq_true_eq]
    have h := BinaryFraction.countedLE_correct (key i).storage (key j).storage
      (BinaryRational.storage_denominator_pos _) (BinaryRational.storage_denominator_pos _)
    constructor
    · intro hfalse
      refine ⟨hji,?_⟩
      apply lt_of_not_ge
      intro hle
      exact Bool.false_ne_true (hfalse.symm.trans (h.mpr hle))
    · intro hlt
      exact Bool.eq_false_iff.mpr (mt h.mp (not_le.mpr hlt.2))

def countedBinaryIndependentKeySampler (p : Fin n → BinaryRational) (l : List (Fin n))
    (s : (Fin n → BinaryRational) × (Fin n → BinaryRational)) : PlannerListOutput n BinaryRational × ℕ :=
  let D := countedBinaryFilter (binaryKeyCoinTest p s.1) l
  let winner := countedBinaryKeyWinner s.2 D.1
  match winner.1 with
  | none => ((none,0,[]),D.2+winner.2+2)
  | some i =>
    let B := countedBinaryFilter (binaryKeyPredecessorTest s.2 i) l
    ((some i,s.2 i,B.1),D.2+winner.2+B.2+4)

lemma countedBinaryIndependentKeySampler_value (p : Fin n → BinaryRational) (l : List (Fin n))
    (s : (Fin n → BinaryRational) × (Fin n → BinaryRational)) :
    (countedBinaryIndependentKeySampler p l s).1=(countedIndependentKeySampler p l s).1 := by
  have hD : (countedBinaryFilter (binaryKeyCoinTest p s.1) l).1=(countedKeyMembership p s.1 l).1 := by
    simp only [countedBinaryFilter_value,binaryKeyCoinTest_value,countedKeyMembership_value]
  have hB (i : Fin n) : (countedBinaryFilter (binaryKeyPredecessorTest s.2 i) l).1=(countedKeyPredecessors s.2 i l).1 := by
    simp only [countedBinaryFilter_value,binaryKeyPredecessorTest_value,countedKeyPredecessors_value]
  simp only [countedBinaryIndependentKeySampler,countedIndependentKeySampler]
  simp only [hD,countedBinaryKeyWinner_value,countedKeyWinner_value,hB]
  cases keyWinnerList s.2 (countedKeyMembership p s.1 l).1 <;> rfl

end ProphetSecretary.Statistics
