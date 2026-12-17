import ProphetSecretary.Statistics.IndependentKeySampler
import ProphetSecretary.Model.TrainingMeasurability

/-! # Measurability of the independent-key sampler -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics

variable {n : ℕ}

lemma measurable_keyWinnerList (l : List (Fin n)) :
    Measurable (fun key : Fin n → ℝ => keyWinnerList key l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    have hm : Measurable (fun q : (Fin n → ℝ) × Option (Fin n) =>
        match q.2 with
        | none => some i
        | some j => if q.1 j≤q.1 i then some i else some j) := by
      apply measurable_from_prod_countable_left
      intro a
      cases a with
      | none => exact measurable_const
      | some j =>
        exact Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
          measurable_const measurable_const
    exact hm.comp (measurable_id.prodMk ih)

lemma measurable_keyPredecessors (A : Finset (Fin n)) (i : Fin n) :
    Measurable (fun key : Fin n → ℝ => A.filter (fun j => j≠i ∧ key j<key i)) := by
  rw [measurable_finset_iff]
  intro j
  simp only [Finset.mem_filter]
  exact measurable_const.and (measurable_const.and (measurableSet_setOf.mp
    (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))))

lemma measurable_independentKeyTransition (A : Finset (Fin n)) (p : Fin n → ℝ) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => independentKeyTransition A p q.1 q.2) := by
  have hD : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      A.filter (fun j => q.1 j≤4*p j/(1+4*p j))) :=
    Probability.measurable_bernoulliSubset A _ _ (fun _ => measurable_const)
      (fun j => (measurable_pi_apply j).comp measurable_fst)
  have hWjoint : Measurable (fun q : (Fin n → ℝ) × Finset (Fin n) =>
      keyWinnerList q.1 (q.2.sort (·≤·))) := by
    apply measurable_from_prod_countable_left
    intro D
    simpa only using measurable_keyWinnerList (D.sort (·≤·))
  have hW := hWjoint.comp (measurable_snd.prodMk hD)
  have hOut : Measurable (fun q : (Fin n → ℝ) × Option (Fin n) =>
      match q.2 with
      | none => (none,0,∅)
      | some i => (some i,q.1 i,A.filter (fun j => j≠i ∧ q.1 j<q.1 i))) := by
    apply measurable_from_prod_countable_left
    intro a
    cases a with
    | none => exact measurable_const
    | some i => exact measurable_const.prodMk ((measurable_pi_apply i).prodMk (measurable_keyPredecessors A i))
  exact hOut.comp (measurable_snd.prodMk hW)

end ProphetSecretary.Statistics
