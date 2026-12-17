import ProphetSecretary.Statistics.IndependentKeyMeasurable

/-!
# Product events for a sampled planner transition

On distinct keys, fixing the selected identity and preceding-key subset
makes the remaining coin/key constraints coordinatewise.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics

variable {n : ℕ}

def keyTransitionRegion (A : Finset (Fin n)) (p : Fin n → ℝ) (i : Fin n) (B : Finset (Fin n))
    (coin key : Fin n → ℝ) : Prop :=
  coin i≤4*p i/(1+4*p i) ∧ (∀ j∈B,key j<key i) ∧
    ∀ j∈A.erase i \ B, 4*p j/(1+4*p j)<coin j ∧ key i<key j

lemma independentKeyTransition_region (A : Finset (Fin n)) (p : Fin n → ℝ) (i : Fin n)
    (hi : i∈A) (B : Finset (Fin n)) (hB : B⊆A.erase i)
    (coin key : Fin n → ℝ) (hk : Function.Injective key) :
    (independentKeyTransition A p coin key).1=some i ∧
      (independentKeyTransition A p coin key).2.2=B ↔keyTransitionRegion A p i B coin key := by
  let D := A.filter (fun j => coin j≤4*p j/(1+4*p j))
  have hw : keyWinnerList key (D.sort (·≤·))=some i ↔
      i∈D ∧ ∀ j∈D,key j≤key i := by
    simpa only [Finset.mem_sort] using keyWinnerList_eq_some_iff key hk (D.sort (·≤·)) i
  have hSample : (independentKeyTransition A p coin key).1=some i ↔
      keyWinnerList key (D.sort (·≤·))=some i := by
    unfold independentKeyTransition
    change (match keyWinnerList key (D.sort (·≤·)) with
      | none => (none,0,∅)
      | some j => (some j,key j,A.filter (fun j' => j'≠j ∧ key j'<key j))).1=some i ↔_
    cases keyWinnerList key (D.sort (·≤·)) <;> simp
  have hSubset : (independentKeyTransition A p coin key).1=some i →
      (independentKeyTransition A p coin key).2.2=A.filter (fun j => j≠i ∧ key j<key i) := by
    intro h
    have hW := hSample.1 h
    simp only [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,hW]
  constructor
  · rintro ⟨hI,hSet⟩
    have hW := hw.1 (hSample.1 hI)
    have hBset : A.filter (fun j => j≠i ∧ key j<key i)=B := (hSubset hI).symm.trans hSet
    refine ⟨(Finset.mem_filter.mp hW.1).2,?_,?_⟩
    · intro j hj
      rw [←hBset] at hj
      exact (Finset.mem_filter.mp hj).2.2
    · intro j hj
      have hja := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).2
      have hji := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
      have hjB := (Finset.mem_sdiff.mp hj).2
      have hK : key i<key j := by
        apply lt_of_le_of_ne
        · exact le_of_not_gt (fun h => hjB (hBset ▸ Finset.mem_filter.mpr ⟨hja,hji,h⟩))
        · exact fun h => hji (hk h.symm)
      refine ⟨?_,hK⟩
      apply lt_of_not_ge
      intro hcoin
      have hjD : j∈D := Finset.mem_filter.mpr ⟨hja,hcoin⟩
      exact not_le_of_gt hK (hW.2 j hjD)
  · rintro ⟨hcoin,hLow,hHigh⟩
    have hD : i∈D := Finset.mem_filter.mpr ⟨hi,hcoin⟩
    have hMax : ∀ j∈D,key j≤key i := by
      intro j hj
      by_cases hji : j=i
      · subst j; rfl
      · by_cases hjB : j∈B
        · exact (hLow j hjB).le
        · have hja := (Finset.mem_filter.mp hj).1
          have hOut : j∈A.erase i \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji,hja⟩,hjB⟩
          exact False.elim (not_le_of_gt (hHigh j hOut).1 (Finset.mem_filter.mp hj).2)
    have hI := hSample.2 (hw.2 ⟨hD,hMax⟩)
    refine ⟨hI,(hSubset hI).trans ?_⟩
    ext j
    constructor
    · intro hj
      have hjA := (Finset.mem_filter.mp hj).1
      have hji := (Finset.mem_filter.mp hj).2.1
      have hkj := (Finset.mem_filter.mp hj).2.2
      by_contra hjB
      exact not_lt_of_gt (hHigh j (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji,hjA⟩,hjB⟩)).2 hkj
    · intro hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (hB hj)).2,
        (Finset.mem_erase.mp (hB hj)).1,hLow j hj⟩

end ProphetSecretary.Statistics
