import ProphetSecretary.Statistics.ScalarKeyRecursion
import ProphetSecretary.Statistics.PlannerRoundedComparisons
import ProphetSecretary.Probability.SortedDyadicClocks

/-! # Coupling exact and rounded independent-key transitions -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n : ℕ}

noncomputable def independentKeyRoundSeed (N : ℕ) (hN : 0<N) (s : IndependentKeySeed n) : IndependentKeySeed n :=
  (fun j => uniformGridRound N hN (s.1 j),fun j => uniformGridRound N hN (s.2 j))

lemma measurable_independentKeyRoundSeed (N : ℕ) (hN : 0<N) :
    Measurable (independentKeyRoundSeed (n := n) N hN) :=
  (measurable_pi_iff.mpr (fun j => (measurable_uniformGridRound N hN).comp
    ((measurable_pi_apply j).comp measurable_fst))).prodMk
    (measurable_pi_iff.mpr (fun j => (measurable_uniformGridRound N hN).comp
      ((measurable_pi_apply j).comp measurable_snd)))

lemma keyWinnerList_eq_of_le_iff {K : Type*} [LinearOrder K] (key rounded : Fin n → K)
    (l : List (Fin n)) (h : ∀ i∈l,∀ j∈l, key i≤key j ↔ rounded i≤rounded j) :
    keyWinnerList key l=keyWinnerList rounded l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have htail : ∀ a∈l,∀ b∈l,key a≤key b ↔rounded a≤rounded b :=
      fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [keyWinnerList,ih htail]
    cases ht : keyWinnerList rounded l with
    | none => rfl
    | some j =>
      have hjl := (keyWinnerList_mem_max rounded l j ht).1
      have hc := h j (List.mem_cons_of_mem _ hjl) i List.mem_cons_self
      by_cases hj : key j≤key i
      · simp only [if_pos hj,if_pos (hc.mp hj)]
      · simp only [if_neg hj,if_neg (mt hc.mpr hj)]

lemma uniformGridRound_lt_iff_on_distinct (A : Finset (Fin n)) (N : ℕ) (hN : 0<N) (u : Fin n → ℝ)
    (hu : Set.InjOn (fun i => uniformGridIndex N hN (u i)) A) (i : Fin n) (hi : i∈A)
    (j : Fin n) (hj : j∈A) :
    uniformGridRound N hN (u i)<uniformGridRound N hN (u j) ↔u i<u j := by
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (monotone_uniformGridRound N hN hn)
  · intro h
    have hle := monotone_uniformGridIndex N hN h.le
    have hne : uniformGridIndex N hN (u i)≠uniformGridIndex N hN (u j) :=
      fun he => h.ne (congrArg u (hu hi hj he))
    change ((uniformGridIndex N hN (u i)).val:ℝ)/(N:ℝ)<
      ((uniformGridIndex N hN (u j)).val:ℝ)/(N:ℝ)
    exact div_lt_div_of_pos_right (by exact_mod_cast lt_of_le_of_ne hle hne) (by positivity)

lemma independentKeyTransition_discrete_round_eq (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) (s : IndependentKeySeed n)
    (hcoin : ∀ j∈A, (s.1 j≤4*p j/(1+4*p j)) ↔
      (uniformGridRound N hN (s.1 j)≤4*p j/(1+4*p j)))
    (hkey : Set.InjOn (fun i => uniformGridIndex N hN (s.2 i)) A) :
    ((independentKeyTransition A p s.1 s.2).1,(independentKeyTransition A p s.1 s.2).2.2)=
      ((independentKeyTransition A p (independentKeyRoundSeed N hN s).1 (independentKeyRoundSeed N hN s).2).1,
       (independentKeyTransition A p (independentKeyRoundSeed N hN s).1 (independentKeyRoundSeed N hN s).2).2.2) := by
  let q := independentKeyRoundSeed N hN s
  let D := A.filter (fun j => q.1 j≤4*p j/(1+4*p j))
  have hD : A.filter (fun j => s.1 j≤4*p j/(1+4*p j))=D := by
    ext j
    simp only [D,Finset.mem_filter]
    by_cases hj : j∈A
    · exact and_congr Iff.rfl (hcoin j hj)
    · simp only [hj,false_and]
  have hlt (i : Fin n) (hi : i∈A) (j : Fin n) (hj : j∈A) : q.2 i<q.2 j ↔s.2 i<s.2 j :=
    uniformGridRound_lt_iff_on_distinct A N hN s.2 hkey i hi j hj
  have hle : ∀ i∈D.sort (·≤·),∀ j∈D.sort (·≤·),s.2 i≤s.2 j ↔q.2 i≤q.2 j := by
    intro i hi j hj
    have hiD : i∈D := by simpa only [Finset.mem_sort] using hi
    have hjD : j∈D := by simpa only [Finset.mem_sort] using hj
    have hiA := (Finset.mem_filter.mp hiD).1
    have hjA := (Finset.mem_filter.mp hjD).1
    simpa only [not_lt] using not_congr (hlt j hjA i hiA).symm
  have hw := keyWinnerList_eq_of_le_iff s.2 q.2 (D.sort (·≤·)) hle
  change ((match keyWinnerList s.2 ((A.filter (fun j => s.1 j≤4*p j/(1+4*p j))).sort (·≤·)) with
      | none => (none,0,∅)
      | some i => (some i,s.2 i,A.filter (fun j => j≠i ∧ s.2 j<s.2 i))).1,
    (match keyWinnerList s.2 ((A.filter (fun j => s.1 j≤4*p j/(1+4*p j))).sort (·≤·)) with
      | none => (none,0,∅)
      | some i => (some i,s.2 i,A.filter (fun j => j≠i ∧ s.2 j<s.2 i))).2.2)=_
  simp only [hD,hw]
  change ((match keyWinnerList q.2 (D.sort (·≤·)) with
      | none => (none,0,∅)
      | some i => (some i,s.2 i,A.filter (fun j => j≠i ∧ s.2 j<s.2 i))).1,
    (match keyWinnerList q.2 (D.sort (·≤·)) with
      | none => (none,0,∅)
      | some i => (some i,s.2 i,A.filter (fun j => j≠i ∧ s.2 j<s.2 i))).2.2)=
    ((match keyWinnerList q.2 (D.sort (·≤·)) with
      | none => (none,0,∅)
      | some i => (some i,q.2 i,A.filter (fun j => j≠i ∧ q.2 j<q.2 i))).1,
    (match keyWinnerList q.2 (D.sort (·≤·)) with
      | none => (none,0,∅)
      | some i => (some i,q.2 i,A.filter (fun j => j≠i ∧ q.2 j<q.2 i))).2.2)
  cases ht : keyWinnerList q.2 (D.sort (·≤·)) with
  | none => rfl
  | some i =>
    have hiD : i∈D := by simpa only [Finset.mem_sort] using (keyWinnerList_mem_max q.2 (D.sort (·≤·)) i ht).1
    have hiA := (Finset.mem_filter.mp hiD).1
    congr 1
    ext j
    by_cases hj : j∈A
    · simp only [Finset.mem_filter,hj,true_and,hlt j hj i hiA]
    · simp only [Finset.mem_filter,hj,false_and]

lemma independentKeyTransition_fraction_round_error (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) (s : IndependentKeySeed n) (hu : ∀ j,s.2 j∈Icc (0:ℝ) 1)
    (hid : (independentKeyTransition A p s.1 s.2).1=
      (independentKeyTransition A p (independentKeyRoundSeed N hN s).1 (independentKeyRoundSeed N hN s).2).1) :
    |(independentKeyTransition A p s.1 s.2).2.1-
      (independentKeyTransition A p (independentKeyRoundSeed N hN s).1 (independentKeyRoundSeed N hN s).2).2.1|≤1/(N:ℝ) := by
  let q := independentKeyRoundSeed N hN s
  let D := A.filter (fun j => s.1 j≤4*p j/(1+4*p j))
  let E := A.filter (fun j => q.1 j≤4*p j/(1+4*p j))
  cases hw : keyWinnerList s.2 (D.sort (·≤·)) with
  | none =>
    have ho : independentKeyTransition A p s.1 s.2=(none,0,∅) := by simp only [independentKeyTransition,show A.filter (fun j => s.1 j≤4*p j/(1+4*p j))=D from rfl,hw]
    rw [ho] at hid ⊢
    cases hr : keyWinnerList q.2 (E.sort (·≤·)) with
    | none =>
      have hq : independentKeyTransition A p q.1 q.2=(none,0,∅) := by simp only [independentKeyTransition,show A.filter (fun j => q.1 j≤4*p j/(1+4*p j))=E from rfl,hr]
      change |0-(independentKeyTransition A p q.1 q.2).2.1|≤_
      rw [hq,sub_self,abs_zero]
      positivity
    | some j =>
      have hq : (independentKeyTransition A p q.1 q.2).1=some j := by simp only [independentKeyTransition,show A.filter (fun j => q.1 j≤4*p j/(1+4*p j))=E from rfl,hr]
      change none=(independentKeyTransition A p q.1 q.2).1 at hid
      rw [hq] at hid
      cases hid
  | some i =>
    have ho : independentKeyTransition A p s.1 s.2=(some i,s.2 i,A.filter (fun j => j≠i ∧ s.2 j<s.2 i)) := by simp only [independentKeyTransition,show A.filter (fun j => s.1 j≤4*p j/(1+4*p j))=D from rfl,hw]
    rw [ho] at hid ⊢
    cases hr : keyWinnerList q.2 (E.sort (·≤·)) with
    | none =>
      have hq : (independentKeyTransition A p q.1 q.2).1=none := by simp only [independentKeyTransition,show A.filter (fun j => q.1 j≤4*p j/(1+4*p j))=E from rfl,hr]
      change some i=(independentKeyTransition A p q.1 q.2).1 at hid
      rw [hq] at hid
      cases hid
    | some j =>
      have hq : independentKeyTransition A p q.1 q.2=(some j,q.2 j,A.filter (fun a => a≠j ∧ q.2 a<q.2 j)) := by simp only [independentKeyTransition,show A.filter (fun j => q.1 j≤4*p j/(1+4*p j))=E from rfl,hr]
      change some i=(independentKeyTransition A p q.1 q.2).1 at hid
      rw [hq,Option.some.injEq] at hid
      subst j
      change |s.2 i-(independentKeyTransition A p q.1 q.2).2.1|≤_
      rw [hq]
      have h := uniformGridRound_bounds N hN (hu i)
      change |s.2 i-uniformGridRound N hN (s.2 i)|≤_
      rw [abs_of_nonneg (sub_nonneg.mpr h.2.1)]
      exact h.2.2

end ProphetSecretary.Statistics
