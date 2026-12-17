import ProphetSecretary.Probability.NormalizedScoreResponse
import ProphetSecretary.Model.ValuePerturbationSupport

/-!
# Coordinate sums of complete-score responses

Duration uses the score of the complete offer vector. Selection uses only
the selected identity's score. Both identities integrate the independent
policy seed as well as the online instance.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

lemma RandomizedPolicy.durationScore_eq_sum_coordinates (π : RandomizedPolicy n) (P : Instance n)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i)) (hB : ∀ i a,|g i a|≤1) :
    π.expectedDurationScore P g=∑ i,∫ ω : π.World,g i (ω.1 i)*π.realizedDuration ω ∂P.worldLaw π.seedLaw := by
  have hi (i : Fin n) : Integrable (fun ω : π.World => g i (ω.1 i)*π.realizedDuration ω) (P.worldLaw π.seedLaw) := by
    have hm : Measurable (fun ω : π.World => g i (ω.1 i)*π.realizedDuration ω) :=
      ((hg i).comp ((measurable_pi_apply i).comp measurable_fst)).mul π.measurable_realizedDuration
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [P.worldTime_mem_unitInterval π.seedLaw π.rule Finset.univ] with ω hω
    change π.realizedDuration ω∈Icc (0:ℝ) 1 at hω
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hω.1]
    exact mul_le_one₀ (hB i _) hω.1 hω.2
  unfold RandomizedPolicy.expectedDurationScore
  simp only [completeScore,Finset.sum_mul]
  exact integral_finsetSum _ (fun i _ => hi i)

lemma RandomizedPolicy.selectedResponse_eq_sum_coordinates (π : RandomizedPolicy n) (P : Instance n)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i)) (hB : ∀ i a,|g i a|≤1) :
    π.selectedResponse P g=∑ i,∫ ω : π.World,g i (ω.1 i)*
      (if π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0) ∂P.worldLaw π.seedLaw := by
  let I := fun (i : Fin n) (ω : π.World) => if π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0
  have hI (i : Fin n) : Measurable (I i) := Measurable.ite
    (π.rule.measurableSet_actualSelects π.measurable_rule (measurable_snd.comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp measurable_fst)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) Finset.univ i)
    measurable_const measurable_const
  have hi (i : Fin n) : Integrable (fun ω : π.World => g i (ω.1 i)*I i ω) (P.worldLaw π.seedLaw) := by
    apply Integrable.of_bound (((hg i).comp ((measurable_pi_apply i).comp measurable_fst)).mul (hI i)).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      change ‖g i (ω.1 i)*I i ω‖≤1
      dsimp only [I]
      split_ifs
      · simpa only [mul_one,Real.norm_eq_abs] using hB i (ω.1 i)
      · simp only [mul_zero,norm_zero,zero_le_one]
  have he : (fun ω : π.World => π.rule.mappedReward g ω.2.2 Finset.univ ω.1 ω.2.1)=
      fun ω => ∑ i,g i (ω.1 i)*I i ω := by
    funext ω
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [I]
    split_ifs <;> simp only [mul_one,mul_zero]
  unfold RandomizedPolicy.selectedResponse
  rw [he,integral_finsetSum _ (fun i _ => hi i)]

end ProphetSecretary.Model
