import ProphetSecretary.Statistics.SharedPilotInputLaw
import ProphetSecretary.Model.EmpiricalConditionalValues
import ProphetSecretary.Model.LearnerConditioning

/-!
# Conditional reward for the common pilot

The complete training law is regrouped into the shared pilot and a fresh
factor. Integrating frozen online rewards over this factor gives the
conditional reward of the actual learner.
-/

open MeasureTheory
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model
variable {n m : ℕ}

abbrev Observed (n m : ℕ) := Reservoir n m × (Fin m → Fin n → ℝ)
abbrev Fresh (m : ℕ) (L : Learner n (2*m)) :=
  (Reservoir n (2*m) × (Fin (2*m) → Fin n → ℝ)) × ((Fin n → ℝ) × L.Seed)

noncomputable def reassemble (L : Learner n (2*m)) (p : Observed n m × Fresh m L) : Input m L :=
  ((trainingBlocks n m).symm (p.1.1,p.2.1.1),(p.1.2,p.2.1.2,p.2.2.1,p.2.2.2))

lemma measurable_reassemble (L : Learner n (2*m)) : Measurable (reassemble L) := by
  have hSamples : Measurable (fun p : Observed n m × Fresh m L => (p.1.1,p.2.1.1)) := by fun_prop
  have hTags : Measurable (fun p : Observed n m × Fresh m L => (p.1.2,p.2.1.2,p.2.2.1,p.2.2.2)) := by fun_prop
  exact ((trainingBlocks n m).symm.measurable.comp hSamples).prodMk hTags

noncomputable def reassembly (L : Learner n (2*m)) : (Observed n m × Fresh m L) ≃ᵐ Input m L where
  toFun := reassemble L
  invFun := independentInputs L
  left_inv := by
    intro p
    simp only [independentInputs,reassemble,pilotInput,onlineTags,innerSeed,MeasurableEquiv.apply_symm_apply]
  right_inv := by
    intro p
    have hSamples : (trainingBlocks n m).symm ((trainingBlocks n m p.1).1,(trainingBlocks n m p.1).2)=p.1 :=
      (trainingBlocks n m).symm_apply_apply p.1
    simp only [independentInputs,reassemble,pilotInput,onlineTags,innerSeed,hSamples]
  measurable_toFun := measurable_reassemble L
  measurable_invFun := by
    change Measurable (independentInputs L)
    have hT : Measurable (fun p : Input m L => trainingBlocks n m p.1) := (trainingBlocks n m).measurable.comp measurable_fst
    unfold independentInputs pilotInput onlineTags innerSeed
    fun_prop

noncomputable def freshLaw (P : Instance n) (m : ℕ) (L : Learner n (2*m)) : Measure (Fresh m L) :=
  ((P.reservoirLaw (2*m)).prod (outerTagRowsLaw n (2*m))).prod ((Instance.clocksLaw n).prod L.seedLaw)

instance freshLaw_probability (P : Instance n) (m : ℕ) (L : Learner n (2*m)) : IsProbabilityMeasure (freshLaw P m L) := by
  unfold freshLaw
  infer_instance

instance inputLaw_probability (P : Instance n) (m : ℕ) (L : Learner n (2*m)) : IsProbabilityMeasure (inputLaw P m L) := by
  unfold inputLaw
  infer_instance

lemma reassemble_measurePreserving (P : Instance n) (m : ℕ) (L : Learner n (2*m)) :
    MeasurePreserving (reassemble L) ((outerCutoffDataLaw P m).prod (freshLaw P m L)) (inputLaw P m L) :=
  (independentInputs_measurePreserving P m L).symm (reassembly L).symm

noncomputable def frozenReward (P : Instance n) (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) : ℝ :=
  ((learner hm L).frozenRandomizedPolicy p.1 p.2).expectedReward P

lemma measurable_frozenReward (P : Instance n) (hm : 1≤m) (L : Learner n (2*m)) :
    Measurable (frozenReward P hm L) := (learner hm L).measurable_frozenExpectedReward P

lemma integrable_frozenReward (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1≤m) (L : Learner n (2*m)) : Integrable (frozenReward P hm L) (inputLaw P m L) :=
  @Learner.integrable_frozenExpectedReward n (sampleBudget m) (learner hm L) P hP
    (inputLaw P m L) (inputLaw_probability P m L)

noncomputable def conditionalReward (P : Instance n) (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) : ℝ :=
  ∫ r, frozenReward P hm L (reassemble L (a,r)) ∂freshLaw P m L

lemma measurable_conditionalReward (P : Instance n) (hm : 1≤m) (L : Learner n (2*m)) :
    Measurable (conditionalReward P hm L) :=
  (((measurable_frozenReward P hm L).comp (measurable_reassemble L)).stronglyMeasurable.integral_prod_right').measurable

lemma integrable_conditionalReward (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1≤m) (L : Learner n (2*m)) : Integrable (conditionalReward P hm L) (outerCutoffDataLaw P m) :=
  ((reassemble_measurePreserving P m L).integrable_comp_of_integrable (integrable_frozenReward P hP hm L)).integral_prod_left

/-- The conditioned performance is integrated under the actual common-pilot law. -/
theorem integral_conditionalReward (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1≤m) (L : Learner n (2*m)) :
    (∫ a, conditionalReward P hm L a ∂outerCutoffDataLaw P m)=(learner hm L).expectedReward P := by
  have hMP := reassemble_measurePreserving P m L
  have hI := hMP.integrable_comp_of_integrable (integrable_frozenReward P hP hm L)
  have hFub := integral_prod (fun p : Observed n m × Fresh m L => frozenReward P hm L (reassemble L p)) hI
  have hMap := integral_map (μ:=(outerCutoffDataLaw P m).prod (freshLaw P m L))
    hMP.measurable.aemeasurable (measurable_frozenReward P hm L).aestronglyMeasurable
  rw [hMP.map_eq] at hMap
  have hActual := @Learner.integral_frozenExpectedReward n (sampleBudget m) (learner hm L) P hP
    (inputLaw P m L) (inputLaw_probability P m L)
  exact hFub.symm.trans (hMap.symm.trans hActual)

end ProphetSecretary.Statistics.SharedPilot
