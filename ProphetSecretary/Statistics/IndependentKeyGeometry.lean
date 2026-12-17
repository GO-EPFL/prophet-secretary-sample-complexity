import ProphetSecretary.Statistics.IndependentKeyRoundingProbability

/-! # Fraction support and strict child-rank decrease -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n : ℕ}

lemma independentKeyTransition_cases (A : Finset (Fin n)) (p coin key : Fin n → ℝ) :
    independentKeyTransition A p coin key=(none,0,∅) ∨
      ∃ i∈A, independentKeyTransition A p coin key=
        (some i,key i,A.filter (fun j => j≠i ∧ key j<key i)) := by
  let D := A.filter (fun j => coin j≤4*p j/(1+4*p j))
  cases hw : keyWinnerList key (D.sort (·≤·)) with
  | none => exact Or.inl (by simp only [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,hw])
  | some i =>
    have hiD : i∈D := by simpa only [Finset.mem_sort] using (keyWinnerList_mem_max key (D.sort (·≤·)) i hw).1
    exact Or.inr ⟨i,(Finset.mem_filter.mp hiD).1,by simp only [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,hw]⟩

lemma independentKeyTransition_fraction_mem (A : Finset (Fin n)) (p coin key : Fin n → ℝ)
    (hu : ∀ i∈A,key i∈Icc (0:ℝ) 1) :
    (independentKeyTransition A p coin key).2.1∈Icc (0:ℝ) 1 := by
  rcases independentKeyTransition_cases A p coin key with h | ⟨i,hi,h⟩
  · rw [h]; exact ⟨le_rfl,zero_le_one⟩
  · rw [h]; exact hu i hi

lemma uniformGridRound_mem (N : ℕ) (hN : 0<N) (u : ℝ) :
    uniformGridRound N hN u∈Icc (0:ℝ) 1 := by
  have hj := (uniformGridIndex N hN u).isLt
  change (uniformGridIndex N hN u).val/(N:ℝ)∈Icc (0:ℝ) 1
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N),
    (div_le_one (by positivity : (0:ℝ)<N)).2 (by exact_mod_cast hj.le)⟩

lemma independentKeyTransition_child_card_lt (A : Finset (Fin n)) (p coin key : Fin n → ℝ)
    (hA : A.Nonempty) : (independentKeyTransition A p coin key).2.2.card<A.card := by
  rcases independentKeyTransition_cases A p coin key with h | ⟨i,hi,h⟩
  · rw [h]; exact Finset.card_pos.mpr hA
  · have hs := (independentKeyTransition_support A p coin key i (by rw [h])).2
    exact lt_of_le_of_lt (Finset.card_le_card hs) (Finset.card_erase_lt_of_mem hi)

end ProphetSecretary.Statistics
