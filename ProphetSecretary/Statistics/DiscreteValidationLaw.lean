import ProphetSecretary.Statistics.DiscreteValidation
import Mathlib.Probability.HasLaw

/-!
# The law of discrete validation

Validation profiles and comparison coins have their actual product law.
Their recorded indices have cumulative masses equal to mean reported
durations. The auxiliary within-category points are independent uniforms
and do not enter the learner's output.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Probability
variable {Y : Type*} [MeasurableSpace Y] {J : ℕ}

noncomputable def validationCategoryLaw (μ : Measure Y) (t : Y → Fin (J+1) → ℝ) : Measure (Fin (J+2)) :=
  (μ.prod Model.Instance.uniformClock).map (fun z => orderedDurationIndex (t z.1) z.2)

lemma validationCategoryLaw_probability (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (hm : ∀ j,Measurable (fun y => t y j)) :
    IsProbabilityMeasure (validationCategoryLaw μ t) :=
  Measure.isProbabilityMeasure_map
    (measurable_orderedDurationIndex (fun j => (hm j).comp measurable_fst) measurable_snd).aemeasurable

lemma validationCategoryLaw_closed (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (hm : ∀ j,Measurable (fun y => t y j))
    (ht : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1) (j : Fin (J+1)) :
    (validationCategoryLaw μ t).real (Iic j.castSucc)=∫ y,t y j ∂μ := by
  have hIndex : Measurable (fun z : Y × ℝ => orderedDurationIndex (t z.1) z.2) :=
    measurable_orderedDurationIndex (fun j => (hm j).comp measurable_fst) measurable_snd
  rw [validationCategoryLaw,map_measureReal_apply hIndex measurableSet_Iic]
  exact orderedDurationIndex_cdf μ t hm ht hRange j

lemma validationCategoryLaw_open_succ (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (hm : ∀ j,Measurable (fun y => t y j))
    (ht : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1) (j : Fin (J+1)) :
    (validationCategoryLaw μ t).real (Iio j.succ)=∫ y,t y j ∂μ := by
  have hEq : Iio j.succ=Iic j.castSucc := by
    ext k
    change k.val<j.val+1 ↔ k.val≤j.val
    omega
  rw [hEq]
  exact validationCategoryLaw_closed μ t hm ht hRange j

lemma validationCategoryLaw_open_zero (μ : Measure Y) (t : Y → Fin (J+1) → ℝ) :
    (validationCategoryLaw μ t).real (Iio (0:Fin (J+2)))=0 := by
  rw [show Iio (0:Fin (J+2))=∅ by ext j; simp]
  exact measureReal_empty

lemma validationPolicyIndex_succ (j : Fin (J+1)) : validationPolicyIndex j.succ=j := by
  apply Fin.ext
  simp [validationPolicyIndex]

/-- At every positive selected category, the implemented policy's
reported mean is the left endpoint of that category's CDF jump. -/
theorem selectedPolicy_reportedMean_eq_left (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (hm : ∀ j,Measurable (fun y => t y j))
    (ht : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1)
    (j : Fin (J+2)) (hj : j≠0) :
    (∫ y,t y (validationPolicyIndex j) ∂μ)=(validationCategoryLaw μ t).real (Iio j) := by
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  rw [validationPolicyIndex_succ]
  exact (validationCategoryLaw_open_succ μ t hm ht hRange k).symm

noncomputable def validationAuxiliaryPoint (μ : Measure Y) (t : Y → Fin (J+1) → ℝ)
    (z : (Y × ℝ) × ℝ) : ℝ :=
  categoricalCDFPoint (validationCategoryLaw μ t) (orderedDurationIndex (t z.1.1) z.1.2,z.2)

/-- The fresh auxiliary tag is independent of both the validation
profile and the actual uniform comparison coin. -/
theorem validationAuxiliaryPoint_measurePreserving (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (hm : ∀ j,Measurable (fun y => t y j)) :
    MeasurePreserving (validationAuxiliaryPoint μ t)
      ((μ.prod Model.Instance.uniformClock).prod Model.Instance.uniformClock) Model.Instance.uniformClock := by
  letI := validationCategoryLaw_probability μ t hm
  have hIndex : MeasurePreserving (fun z : Y × ℝ => orderedDurationIndex (t z.1) z.2)
      (μ.prod Model.Instance.uniformClock) (validationCategoryLaw μ t) :=
    ⟨measurable_orderedDurationIndex (fun j => (hm j).comp measurable_fst) measurable_snd,rfl⟩
  exact (categoricalCDFPoint_measurePreserving (validationCategoryLaw μ t)).comp
    (hIndex.prod (MeasurePreserving.id Model.Instance.uniformClock))

/-- The complete auxiliary vector has the independent uniform clock
law, rather than merely correct one-dimensional marginal laws. -/
theorem validationAuxiliaryPoints_measurePreserving (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (hm : ∀ j,Measurable (fun y => t y j)) (m : ℕ) :
    MeasurePreserving (fun z : Fin m → (Y × ℝ) × ℝ => fun i => validationAuxiliaryPoint μ t (z i))
      (Measure.pi (fun _ : Fin m => (μ.prod Model.Instance.uniformClock).prod Model.Instance.uniformClock))
      (Model.Instance.clocksLaw m) :=
  measurePreserving_pi _ _ (fun _ => validationAuxiliaryPoint_measurePreserving μ t hm)

end ProphetSecretary.Statistics.Calibration
