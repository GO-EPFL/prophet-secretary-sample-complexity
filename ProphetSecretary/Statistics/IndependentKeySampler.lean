import ProphetSecretary.Probability.BernoulliSubset
import ProphetSecretary.Statistics.PlannerWeights
import ProphetSecretary.Analysis.ArithmeticScan

/-!
# A planner transition from independent coins and keys

The first uniform vector supplies Bernoulli membership. The independent
second vector supplies the maximum key and the preceding-key subset.
A leftmost maximum fixes the tie convention on raw inputs.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ}

def keyWinnerList {K : Type*} [LinearOrder K] (key : Fin n → K) : List (Fin n) → Option (Fin n)
  | [] => none
  | i::l => match keyWinnerList key l with
    | none => some i
    | some j => if key j≤key i then some i else some j

@[simp] lemma keyWinnerList_none {K : Type*} [LinearOrder K] (key : Fin n → K) (l : List (Fin n)) :
    keyWinnerList key l=none ↔ l=[] := by
  cases l with
  | nil => simp [keyWinnerList]
  | cons i l =>
    cases ht : keyWinnerList key l with
    | none => simp only [keyWinnerList,ht,Option.some_ne_none,List.cons_ne_nil]
    | some j =>
      simp only [keyWinnerList,ht]
      split_ifs <;> simp

lemma keyWinnerList_mem_max {K : Type*} [LinearOrder K] (key : Fin n → K) (l : List (Fin n))
    (i : Fin n) (hi : keyWinnerList key l=some i) : i∈l ∧ ∀ j∈l,key j≤key i := by
  induction l generalizing i with
  | nil => simp [keyWinnerList] at hi
  | cons a l ih =>
    rw [keyWinnerList] at hi
    cases ht : keyWinnerList key l with
    | none =>
      rw [ht] at hi
      have he := (keyWinnerList_none key l).1 ht
      subst l
      simp only [Option.some.injEq] at hi
      subst i
      simp
    | some b =>
      simp only [ht] at hi
      have hb := ih b ht
      by_cases h : key b≤key a
      · rw [if_pos h,Option.some.injEq] at hi
        subst i
        exact ⟨List.mem_cons_self,fun j hj => (List.mem_cons.mp hj).elim (fun e => by rw [e]) (fun hj => (hb.2 j hj).trans h)⟩
      · rw [if_neg h,Option.some.injEq] at hi
        subst i
        exact ⟨List.mem_cons_of_mem _ hb.1,fun j hj => (List.mem_cons.mp hj).elim
          (fun e => by rw [e]; exact (lt_of_not_ge h).le) (fun hj => hb.2 j hj)⟩

lemma keyWinnerList_eq_some_iff {K : Type*} [LinearOrder K] (key : Fin n → K)
    (hk : Function.Injective key) (l : List (Fin n)) (i : Fin n) :
    keyWinnerList key l=some i ↔ i∈l ∧ ∀ j∈l,key j≤key i := by
  refine ⟨keyWinnerList_mem_max key l i,?_⟩
  rintro ⟨hi,hmax⟩
  cases he : keyWinnerList key l with
  | none => rw [(keyWinnerList_none key l).1 he] at hi; simp at hi
  | some j =>
    have hj := keyWinnerList_mem_max key l j he
    have hEq : j=i := hk (le_antisymm (hmax j hj.1) (hj.2 i hi))
    rw [hEq]

def independentKeyTransition {K : Type*} [Field K] [LinearOrder K]
    (A : Finset (Fin n)) (p : Fin n → K) (coin key : Fin n → K) :
    Option (Fin n) × K × Finset (Fin n) :=
  let D := A.filter (fun j => coin j≤4*p j/(1+4*p j))
  match keyWinnerList key (D.sort (·≤·)) with
  | none => (none,0,∅)
  | some i => (some i,key i,A.filter (fun j => j≠i ∧ key j<key i))

lemma independentKeyTransition_null {K : Type*} [Field K] [LinearOrder K]
    (A : Finset (Fin n)) (p : Fin n → K) (coin key : Fin n → K) :
    (independentKeyTransition A p coin key).1=none ↔
      A.filter (fun j => coin j≤4*p j/(1+4*p j))=∅ := by
  let D := A.filter (fun j => coin j≤4*p j/(1+4*p j))
  cases h : keyWinnerList key (D.sort (·≤·)) with
  | none =>
    have he := (keyWinnerList_none key (D.sort (·≤·))).1 h
    have hD : D=∅ := by
      have hEq := congrArg List.toFinset he
      simpa using hEq
    simp [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,hD,keyWinnerList]
  | some j =>
    have hm := keyWinnerList_mem_max key (D.sort (·≤·)) j h
    have hD : D≠∅ := by intro h0; simpa [h0] using hm.1
    simp [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,h,hD]

lemma independentKeyTransition_support {K : Type*} [Field K] [LinearOrder K]
    (A : Finset (Fin n)) (p : Fin n → K) (coin key : Fin n → K) (i : Fin n)
    (hi : (independentKeyTransition A p coin key).1=some i) :
    i∈A ∧ (independentKeyTransition A p coin key).2.2⊆A.erase i := by
  let D := A.filter (fun j => coin j≤4*p j/(1+4*p j))
  cases h : keyWinnerList key (D.sort (·≤·)) with
  | none =>
    have hNone : (independentKeyTransition A p coin key).1=none := by
      simp only [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,h]
    rw [hNone] at hi
    cases hi
  | some j =>
    have hSome : independentKeyTransition A p coin key=(some j,key j,A.filter (fun b => b≠j ∧ key b<key j)) := by
      simp only [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,h]
    rw [hSome] at hi ⊢
    simp only [Option.some.injEq] at hi
    subst i
    have hm := keyWinnerList_mem_max key (D.sort (·≤·)) j h
    have hjD : j∈D := by simpa using hm.1
    refine ⟨(Finset.mem_filter.mp hjD).1,?_⟩
    intro b hb
    simp only [Finset.mem_filter] at hb
    exact Finset.mem_erase.mpr ⟨hb.2.1,hb.1⟩

end ProphetSecretary.Statistics
