import ProphetSecretary.Model.ValueShiftComparison
import ProphetSecretary.Model.ValueResponseIntegrals

/-!
# Selection under observed value transformations

Both the selected-response integral and a candidate's fixed-value
selection probability transport along the same causal value pullback.
No inverse of the displayed values is required.
-/

open MeasureTheory Filter
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma RandomizedPolicy.selectedResponse_mapValues (π : RandomizedPolicy n) (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i, ∀ᵐ x ∂P.law i, 0≤f i x)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i, Measurable (g i)) :
    π.selectedResponse (P.mapValues f hf hn) g=
      (π.pullbackValuesIndexed f hf).selectedResponse P (fun i x => g i (f i x)) := by
  have hm := P.transformWorld_measurePreserving f hf hn π.seedLaw
  have hg' := π.rule.measurable_mappedReward π.measurable_rule g hg
    (measurable_snd.comp measurable_snd) (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) Finset.univ
  let F : π.World → ℝ := fun ω => π.rule.mappedReward g ω.2.2 Finset.univ ω.1 ω.2.1
  have hF : Measurable F := hg'
  change (∫ ω : π.World,F ω ∂(P.mapValues f hf hn).worldLaw π.seedLaw)=
    ∫ ω : π.World,(π.rule.pullbackValuesBy id (fun _ => f)).mappedReward (fun i x => g i (f i x))
      ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw π.seedLaw
  rw [← hm.hasLaw.integral_comp hF.aestronglyMeasurable]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  dsimp only [F]
  unfold Policy.mappedReward
  apply Finset.sum_congr rfl
  intro i _
  have he := π.rule.pullbackValuesBy_actualSelects_iff id (fun _ => f)
    ω.2.2 Finset.univ ω.1 ω.2.1 i
  change (if π.rule.ActualSelects ω.2.2 Finset.univ (fun j => f j (ω.1 j)) ω.2.1 i then _ else 0)=_
  by_cases hi : π.rule.ActualSelects ω.2.2 Finset.univ (fun j => f j (ω.1 j)) ω.2.1 i
  · simp only [if_pos hi,if_pos (he.mpr hi)]
    rfl
  · simp only [if_neg hi,if_neg (mt he.mp hi)]

lemma RandomizedPolicy.selectionProbabilityAtValue_mapValues (π : RandomizedPolicy n) (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i, ∀ᵐ x ∂P.law i, 0≤f i x) (i : Fin n) (a : ℝ) :
    (π.pullbackValuesIndexed f hf).rule.selectionProbabilityAtValue P π.seedLaw i a=
      π.rule.selectionProbabilityAtValue (P.mapValues f hf hn) π.seedLaw i (f i a) := by
  have hm := P.transformWorld_measurePreserving f hf hn π.seedLaw
  have hg : Measurable (fun ω : π.World => π.rule.selectionIndicatorAtValue i (ω,f i a)) :=
    (π.rule.measurable_selectionIndicatorAtValue π.measurable_rule i).comp
      (measurable_id.prodMk measurable_const)
  unfold Policy.selectionProbabilityAtValue
  rw [← hm.hasLaw.integral_comp hg.aestronglyMeasurable]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have he := π.rule.pullbackValuesBy_actualSelects_iff id (fun _ => f)
    ω.2.2 Finset.univ (Function.update ω.1 i a) ω.2.1 i
  have hUpdate : (fun j => f j (Function.update ω.1 i a j))=
      Function.update (fun j => f j (ω.1 j)) i (f i a) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [hUpdate] at he
  change (if (π.rule.pullbackValuesBy id (fun _ => f)).ActualSelects ω.2.2 Finset.univ
      (Function.update ω.1 i a) ω.2.1 i then (1:ℝ) else 0)=_
  change _=(if π.rule.ActualSelects ω.2.2 Finset.univ
      (Function.update (fun j => f j (ω.1 j)) i (f i a)) ω.2.1 i then (1:ℝ) else 0)
  exact if_congr he rfl rfl

end ProphetSecretary.Model
