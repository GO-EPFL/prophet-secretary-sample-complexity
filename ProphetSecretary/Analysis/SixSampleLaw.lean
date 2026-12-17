import ProphetSecretary.Analysis.SixSampleEstimator
import ProphetSecretary.Analysis.MultilevelEstimatorMoments

/-!
# Independent law of the six-sample recursive tree

A correction row contains one transition seed and independent upper and
lower subtrees. All six correction rows are independent of the six trees
used by the preceding-level average.
-/

open MeasureTheory

namespace ProphetSecretary.Analysis

abbrev SixSampleStepData (Seed : Type*) (r : ℕ) :=
  (Fin 6 → SixSampleTree Seed (r+1)) ×
    (Fin 6 → Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r))

def sixSampleOneEquiv (Seed : Type*) : SixSampleTree Seed 1 ≃ (Fin 6 → Seed) where
  toFun t := match t with | .one s => s
  invFun := .one
  left_inv t := by cases t; rfl
  right_inv _ := rfl

def sixSampleStepEquiv (Seed : Type*) (r : ℕ) : SixSampleTree Seed (r+2) ≃ SixSampleStepData Seed r where
  toFun t := match t with | .step p s u l => (p,fun j => (s j,u j,l j))
  invFun t := .step t.1 (fun j => (t.2 j).1) (fun j => (t.2 j).2.1) (fun j => (t.2 j).2.2)
  left_inv t := by cases t; rfl
  right_inv _ := rfl

@[implicit_reducible] def sixSampleTreeSpace (Seed : Type*) [MeasurableSpace Seed] : (r : ℕ) → MeasurableSpace (SixSampleTree Seed r)
  | 0 => ⊤
  | 1 => MeasurableSpace.comap (sixSampleOneEquiv Seed) inferInstance
  | r+2 =>
    letI : MeasurableSpace (SixSampleTree Seed (r+1)) := sixSampleTreeSpace Seed (r+1)
    letI : MeasurableSpace (SixSampleTree Seed r) := sixSampleTreeSpace Seed r
    MeasurableSpace.comap (sixSampleStepEquiv Seed r) inferInstance

instance {Seed : Type*} [MeasurableSpace Seed] (r : ℕ) : MeasurableSpace (SixSampleTree Seed r) :=
  sixSampleTreeSpace Seed r

def sixSampleOneMeasurableEquiv (Seed : Type*) [MeasurableSpace Seed] :
    SixSampleTree Seed 1 ≃ᵐ (Fin 6 → Seed) where
  toEquiv := sixSampleOneEquiv Seed
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.mpr
    exact measurable_id

def sixSampleStepMeasurableEquiv (Seed : Type*) [MeasurableSpace Seed] (r : ℕ) :
    SixSampleTree Seed (r+2) ≃ᵐ SixSampleStepData Seed r where
  toEquiv := sixSampleStepEquiv Seed r
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.mpr
    exact measurable_id

noncomputable def sixSampleTreeLaw {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed) :
    (r : ℕ) → Measure (SixSampleTree Seed r)
  | 0 => Measure.dirac .zero
  | 1 => Measure.map (sixSampleOneMeasurableEquiv Seed).symm (Measure.pi fun _ : Fin 6 => μ)
  | r+2 => Measure.map (sixSampleStepMeasurableEquiv Seed r).symm
      ((Measure.pi fun _ : Fin 6 => sixSampleTreeLaw μ (r+1)).prod
        (Measure.pi fun _ : Fin 6 => μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))))

instance sixSampleTreeLaw_probability {Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) : IsProbabilityMeasure (sixSampleTreeLaw μ r) := by
  induction r using Nat.twoStepInduction with
  | zero => change IsProbabilityMeasure (Measure.dirac _); infer_instance
  | one => exact Measure.isProbabilityMeasure_map (sixSampleOneMeasurableEquiv Seed).symm.measurable.aemeasurable
  | more r ih₀ ih₁ =>
    letI := ih₀
    letI := ih₁
    exact Measure.isProbabilityMeasure_map (sixSampleStepMeasurableEquiv Seed r).symm.measurable.aemeasurable

noncomputable def sixSampleStepLaw {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed) (r : ℕ) :
    Measure (SixSampleStepData Seed r) :=
  (Measure.pi fun _ : Fin 6 => sixSampleTreeLaw μ (r+1)).prod
    (Measure.pi fun _ : Fin 6 => μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r)))

instance sixSampleStepLaw_probability {Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) : IsProbabilityMeasure (sixSampleStepLaw μ r) := by
  unfold sixSampleStepLaw
  infer_instance

theorem sixSampleStep_measurePreserving {Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) (r : ℕ) :
    MeasurePreserving (sixSampleStepMeasurableEquiv Seed r) (sixSampleTreeLaw μ (r+2)) (sixSampleStepLaw μ r) := by
  refine ⟨(sixSampleStepMeasurableEquiv Seed r).measurable,?_⟩
  rw [sixSampleTreeLaw,Measure.map_map (sixSampleStepMeasurableEquiv Seed r).measurable
    (sixSampleStepMeasurableEquiv Seed r).symm.measurable]
  simp [Function.comp_def,sixSampleStepLaw]

theorem sixSampleOne_measurePreserving {Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) :
    MeasurePreserving (sixSampleOneMeasurableEquiv Seed) (sixSampleTreeLaw μ 1) (Measure.pi fun _ : Fin 6 => μ) := by
  refine ⟨(sixSampleOneMeasurableEquiv Seed).measurable,?_⟩
  rw [sixSampleTreeLaw,Measure.map_map (sixSampleOneMeasurableEquiv Seed).measurable
    (sixSampleOneMeasurableEquiv Seed).symm.measurable]
  simp [Function.comp_def]

end ProphetSecretary.Analysis
