import ProphetSecretary.Statistics.IndependentKeySampler

/-! # The null mass of the independent-key transition -/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n : ℕ}

noncomputable def plannerMembershipProbability (p : ℝ) : ℝ := 4*p/(1+4*p)

lemma plannerMembershipProbability_mem {p : ℝ} (hp : 0≤p) :
    plannerMembershipProbability p∈Icc (0:ℝ) 1 := by
  have hd : 0<1+4*p := by positivity
  exact ⟨div_nonneg (by positivity) hd.le,(div_le_one hd).2 (by linarith only [hp])⟩

lemma one_sub_plannerMembershipProbability {p : ℝ} (hp : 0≤p) :
    1-plannerMembershipProbability p=1/(1+4*p) := by
  unfold plannerMembershipProbability
  field_simp
  ring

lemma bernoulliPlanner_null_mass (A : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j) :
    (Instance.clocksLaw n).real {u | bernoulliSubset A (fun j => plannerMembershipProbability (p j)) u=∅}=
      1/plannerWeight A p := by
  rw [bernoulliSubset_probability A ∅ _ (fun j hj => plannerMembershipProbability_mem (hp j hj)) (Finset.empty_subset _)]
  simp only [Finset.prod_empty,one_mul,Finset.sdiff_empty]
  calc
    _ = ∏ j∈A, 1/(1+4*p j) := Finset.prod_congr rfl (fun j hj => one_sub_plannerMembershipProbability (hp j hj))
    _ = _ := by simp only [one_div,plannerWeight,Finset.prod_inv_distrib]

lemma independentKeyTransition_null_probability (A : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j) :
    ((Instance.clocksLaw n).prod (Instance.clocksLaw n)).real
      {u | (independentKeyTransition A p u.1 u.2).1=none}=1/plannerWeight A p := by
  let E := {u : Fin n → ℝ | bernoulliSubset A (fun j => plannerMembershipProbability (p j)) u=∅}
  have hE : MeasurableSet E := measurableSet_bernoulliSubset_fiber A ∅ _
  have he : {u : (Fin n → ℝ) × (Fin n → ℝ) | (independentKeyTransition A p u.1 u.2).1=none}=
      Prod.fst ⁻¹' E := by
    ext u
    exact independentKeyTransition_null A p u.1 u.2
  rw [he,Measure.real,(measurePreserving_fst : MeasurePreserving Prod.fst
    ((Instance.clocksLaw n).prod (Instance.clocksLaw n)) (Instance.clocksLaw n)).measure_preimage hE.nullMeasurableSet]
  exact bernoulliPlanner_null_mass A p hp

end ProphetSecretary.Statistics
