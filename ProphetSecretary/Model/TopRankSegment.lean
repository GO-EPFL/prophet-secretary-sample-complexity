import ProphetSecretary.Analysis.RankMass
import ProphetSecretary.Model.ProphetWinner

/-!
# Upper rank segments with whole atoms

Values above the cut level are eligible. At the cut level the smallest
identities enter first. This is the same order used by the prophet winner.
-/

open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

def upperRankSegment (a : ℝ) (j : ℕ) (i : Fin n) : Set ℝ :=
  {x | a<x ∨ x=a ∧ i.val<j}

lemma measurableSet_upperRankSegment (a : ℝ) (j : ℕ) (i : Fin n) :
    MeasurableSet (upperRankSegment a j i) := by
  apply (measurableSet_lt measurable_const measurable_id).union
  apply (measurableSet_eq_fun measurable_id measurable_const).inter
  by_cases h : i.val<j
  · convert (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)) using 1
    ext x
    exact iff_true_intro h
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ)) using 1
    ext x
    exact iff_false_intro h


lemma upperRankSegment_upward (a : ℝ) (j : ℕ) (i : Fin n) :
    IsUpperSet (upperRankSegment a j i) := by
  intro x y hxy hx
  rcases hx with hx | ⟨rfl,hi⟩
  · exact Or.inl (hx.trans_le hxy)
  · rcases eq_or_lt_of_le hxy with h | h
    · exact Or.inr ⟨h.symm,hi⟩
    · exact Or.inl h

lemma upperRankSegment_winner (a : ℝ) (j : ℕ) (x : Fin n → ℝ) (i k : Fin n)
    (hi : ProphetWins x i) (hk : x k∈upperRankSegment a j k) :
    x i∈upperRankSegment a j i := by
  have hki : x k≤x i := (Instance.le_maximum x k).trans_eq hi.2.1.symm
  rcases hk with hk | ⟨hk,hj⟩
  · exact Or.inl (hk.trans_le hki)
  · by_cases h : a<x i
    · exact Or.inl h
    · have he : x i=a := le_antisymm (not_lt.mp h) (hk ▸ hki)
      have hindex : i≤k := hi.2.2 k (hk.trans he.symm |>.trans hi.2.1)
      exact Or.inr ⟨he,lt_of_le_of_lt hindex hj⟩

lemma Instance.upperRankSegment_count (P : Instance n) (a : ℝ) (j : ℕ) :
    (∑ i,(P.law i).real (upperRankSegment a j i))=
      P.tailCount a+ProphetSecretary.Analysis.rankMass (fun i => (P.law i).real {a}) j := by
  unfold Instance.tailCount ProphetSecretary.Analysis.rankMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val<j
  · have he : upperRankSegment a j i=Ioi a∪{a} := by ext x; simp only [upperRankSegment,Set.mem_setOf_eq,hi,and_true,Set.mem_union,Set.mem_Ioi,Set.mem_singleton_iff]
    rw [he,measureReal_union (by simp : Disjoint (Ioi a) {a}) (measurableSet_singleton a)]
    simp only [hi,if_true]
    rfl
  · have he : upperRankSegment a j i=Ioi a := by ext x; simp only [upperRankSegment,Set.mem_setOf_eq,hi,and_false,or_false,Set.mem_Ioi]
    simp only [he,hi,if_false,add_zero]
    rfl

/-- Choosing the ordered atoms at a fixed quantile level keeps the
expected count between the target and target plus one. -/
theorem Instance.exists_upperRankSegment_at_level (P : Instance n) {a B : ℝ}
    (hOpen : P.tailCount a≤B)
    (hClosed : B≤P.tailCount a+∑ i,(P.law i).real {a}) :
    ∃ j : ℕ, j≤n ∧ B≤∑ i,(P.law i).real (upperRankSegment a j i) ∧
      (∑ i,(P.law i).real (upperRankSegment a j i))≤B+1 := by
  obtain ⟨j,hj,hLo,hHi⟩ := ProphetSecretary.Analysis.exists_rankMass_cut
    (fun i => (P.law i).real {a}) (fun i => measureReal_le_one) hOpen hClosed
  refine ⟨j,hj,?_,?_⟩ <;> rw [P.upperRankSegment_count] <;> assumption

end ProphetSecretary.Model
