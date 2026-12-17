import ProphetSecretary.Statistics.IndependentKeySampler
import ProphetSecretary.Statistics.ScalarPlannerWorkData

/-! # Counted list scans for independent-key sampling -/

open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K]

def countedKeyMembership (p coin : Fin n → K) : List (Fin n) → List (Fin n) × ℕ
  | [] => ([],1)
  | i::l =>
    let q := countedKeyMembership p coin l
    if coin i≤4*p i/(1+4*p i) then (i::q.1,q.2+12) else (q.1,q.2+11)

lemma countedKeyMembership_value (p coin : Fin n → K) (l : List (Fin n)) :
    (countedKeyMembership p coin l).1=l.filter (fun i => decide (coin i≤4*p i/(1+4*p i))) := by
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : coin i≤4*p i/(1+4*p i) <;> simp [countedKeyMembership,h,ih]

lemma countedKeyMembership_work (p coin : Fin n → K) (l : List (Fin n)) :
    (countedKeyMembership p coin l).2≤1+12*l.length := by
  induction l with
  | nil => simp [countedKeyMembership]
  | cons i l ih => simp only [countedKeyMembership,List.length_cons]; split_ifs <;> dsimp only <;> omega

def countedKeyWinner (key : Fin n → K) : List (Fin n) → Option (Fin n) × ℕ
  | [] => (none,1)
  | i::l =>
    let q := countedKeyWinner key l
    match q.1 with
    | none => (some i,q.2+3)
    | some j => (if key j≤key i then some i else some j,q.2+5)

omit [Field K] in
lemma countedKeyWinner_value (key : Fin n → K) (l : List (Fin n)) :
    (countedKeyWinner key l).1=keyWinnerList key l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [countedKeyWinner,keyWinnerList]
    rw [ih]
    cases keyWinnerList key l <;> rfl

omit [Field K] in
lemma countedKeyWinner_work (key : Fin n → K) (l : List (Fin n)) :
    (countedKeyWinner key l).2≤1+5*l.length := by
  induction l with
  | nil => simp [countedKeyWinner]
  | cons i l ih => simp only [countedKeyWinner,List.length_cons]; split <;> dsimp only <;> omega

def countedKeyPredecessors (key : Fin n → K) (i : Fin n) : List (Fin n) → List (Fin n) × ℕ
  | [] => ([],1)
  | j::l =>
    let q := countedKeyPredecessors key i l
    if j≠i ∧ key j<key i then (j::q.1,q.2+8) else (q.1,q.2+7)

omit [Field K] in
lemma countedKeyPredecessors_value (key : Fin n → K) (i : Fin n) (l : List (Fin n)) :
    (countedKeyPredecessors key i l).1=l.filter (fun j => decide (j≠i ∧ key j<key i)) := by
  induction l with
  | nil => rfl
  | cons j l ih => by_cases h : j≠i ∧ key j<key i <;> simp [countedKeyPredecessors,h,ih]

omit [Field K] in
lemma countedKeyPredecessors_work (key : Fin n → K) (i : Fin n) (l : List (Fin n)) :
    (countedKeyPredecessors key i l).2≤1+8*l.length := by
  induction l with
  | nil => simp [countedKeyPredecessors]
  | cons j l ih => simp only [countedKeyPredecessors,List.length_cons]; split_ifs <;> dsimp only <;> omega

def countedIndependentKeySampler (p : Fin n → K) (l : List (Fin n))
    (s : (Fin n → K) × (Fin n → K)) : PlannerListOutput n K × ℕ :=
  let D := countedKeyMembership p s.1 l
  let winner := countedKeyWinner s.2 D.1
  match winner.1 with
  | none => ((none,0,[]),D.2+winner.2+2)
  | some i =>
    let B := countedKeyPredecessors s.2 i l
    ((some i,s.2 i,B.1),D.2+winner.2+B.2+4)

lemma countedIndependentKeySampler_work (p : Fin n → K) (l : List (Fin n))
    (s : (Fin n → K) × (Fin n → K)) :
    (countedIndependentKeySampler p l s).2≤40*(l.length+1) := by
  have hd := countedKeyMembership_work p s.1 l
  have hlen : (countedKeyMembership p s.1 l).1.length≤l.length := by
    rw [countedKeyMembership_value]; exact List.length_filter_le _ _
  have hw := countedKeyWinner_work s.2 (countedKeyMembership p s.1 l).1
  unfold countedIndependentKeySampler
  dsimp only
  split
  · dsimp only; omega
  · rename_i i _
    have hb := countedKeyPredecessors_work s.2 i l
    dsimp only
    omega

lemma countedIndependentKeySampler_child (p : Fin n → K) (l : List (Fin n))
    (s : (Fin n → K) × (Fin n → K)) :
    ∃ predicate : Fin n → Bool,(countedIndependentKeySampler p l s).1.2.2=l.filter predicate := by
  unfold countedIndependentKeySampler
  dsimp only
  split
  · exact ⟨fun _ => false,by simp⟩
  · rename_i i _
    exact ⟨fun j => decide (j≠i ∧ s.2 j<s.2 i),countedKeyPredecessors_value s.2 i l⟩

lemma countedIndependentKeySampler_nodup (p : Fin n → K) (l : List (Fin n)) (hl : l.Nodup)
    (s : (Fin n → K) × (Fin n → K)) : (countedIndependentKeySampler p l s).1.2.2.Nodup := by
  obtain ⟨q,hq⟩ := countedIndependentKeySampler_child p l s
  rw [hq]
  exact hl.filter _

lemma countedIndependentKeySampler_sorted (p : Fin n → K) (l : List (Fin n)) (hl : l.Pairwise (·≤·))
    (s : (Fin n → K) × (Fin n → K)) : (countedIndependentKeySampler p l s).1.2.2.Pairwise (·≤·) := by
  obtain ⟨q,hq⟩ := countedIndependentKeySampler_child p l s
  rw [hq]
  exact hl.filter _

lemma countedIndependentKeySampler_value (p : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) (hSorted : l.Pairwise (·≤·)) (s : (Fin n → ℝ) × (Fin n → ℝ)) :
    plannerListOutputToSet (countedIndependentKeySampler p l s).1=
      independentKeyTransition l.toFinset p s.1 s.2 := by
  let D := countedKeyMembership p s.1 l
  have hDN : D.1.Nodup := by rw [countedKeyMembership_value]; exact hl.filter _
  have hDS : D.1.Pairwise (·≤·) := by rw [countedKeyMembership_value]; exact hSorted.filter _
  have hDF : D.1.toFinset=l.toFinset.filter (fun i => s.1 i≤4*p i/(1+4*p i)) := by
    ext i
    simp [D,countedKeyMembership_value]
  have hSort : (l.toFinset.filter (fun i => s.1 i≤4*p i/(1+4*p i))).sort (·≤·)=D.1 := by
    rw [←hDF]
    exact (List.toFinset_sort (·≤·) hDN).2 hDS
  unfold countedIndependentKeySampler independentKeyTransition
  dsimp only
  rw [hSort]
  simp only [countedKeyWinner_value]
  change plannerListOutputToSet (match keyWinnerList s.2 D.1 with
    | none => ((none,0,[]),D.2+(countedKeyWinner s.2 D.1).2+2)
    | some i => ((some i,s.2 i,(countedKeyPredecessors s.2 i l).1),D.2+(countedKeyWinner s.2 D.1).2+(countedKeyPredecessors s.2 i l).2+4)).1=_
  cases keyWinnerList s.2 D.1 with
  | none => rfl
  | some i =>
    simp only [plannerListOutputToSet,countedKeyPredecessors_value]
    have hset : (l.filter (fun a => decide (a≠i ∧ s.2 a<s.2 i))).toFinset=
        l.toFinset.filter (fun a => a≠i ∧ s.2 a<s.2 i) := by
      ext j
      simp
    exact congrArg (fun B : Finset (Fin n) => (some i,s.2 i,B)) hset

end ProphetSecretary.Statistics
