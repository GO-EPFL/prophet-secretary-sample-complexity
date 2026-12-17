import ProphetSecretary.Statistics.DiscreteTargetMoments
import ProphetSecretary.Statistics.ParameterizedValidation
import ProphetSecretary.Statistics.DiscreteOfflineStatistics
import ProphetSecretary.Statistics.DiscreteCalibratedDuration

/-!
# The analytical extension of discrete validation

Each actual validation profile and comparison coin receives one further
independent uniform tag. These tags construct the uniform rank used in
the proof. Erasing them preserves the actual offline law and every
prepared online policy.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed]

abbrev DiscreteAnalyticData (n m J : ℕ) (TSeed PSeed : Type) :=
  DiscreteFirstInformation n m J TSeed × (Fin m → (World n (PolicyQueryArray n J PSeed) × ℝ) × ℝ)

noncomputable def discreteFirstInformationLaw (P : Instance n) (νT : Measure TSeed) : Measure (DiscreteFirstInformation n m J TSeed) :=
  (P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => νT))

noncomputable def discreteAnalyticDataLaw (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed) :
    Measure (DiscreteAnalyticData n m J TSeed PSeed) :=
  (discreteFirstInformationLaw P νT).prod
    (Measure.pi (fun _ : Fin m => ((P.worldLaw (policyQueryArrayLaw (J:=J) νP)).prod Instance.uniformClock).prod Instance.uniformClock))

instance (P : Instance n) (νT : Measure TSeed) [IsProbabilityMeasure νT] :
    IsProbabilityMeasure (discreteFirstInformationLaw (m:=m) (J:=J) P νT) := by unfold discreteFirstInformationLaw; infer_instance

instance (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    IsProbabilityMeasure (discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP) := by unfold discreteAnalyticDataLaw; infer_instance

def eraseDiscreteAnalyticTags (d : DiscreteAnalyticData n m J TSeed PSeed) : DiscreteOfflineData n m J TSeed PSeed :=
  (d.1,fun l => (d.2 l).1)

lemma eraseDiscreteAnalyticTags_measurePreserving (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    MeasurePreserving (eraseDiscreteAnalyticTags (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed))
      (discreteAnalyticDataLaw P νT νP) (discreteOfflineDataLaw P νT νP) :=
  (MeasurePreserving.id (discreteFirstInformationLaw P νT)).prod
    (measurePreserving_pi _ _ (fun _ : Fin m => measurePreserving_fst))

lemma discreteAnalyticTags_mem_unit (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    ∀ᵐ d : DiscreteAnalyticData n m J TSeed PSeed ∂discreteAnalyticDataLaw P νT νP,
      ∀ l,(d.2 l).2∈Icc (0:ℝ) 1 := by
  have hTags : MeasurePreserving
      (fun z : Fin m → (World n (PolicyQueryArray n J PSeed) × ℝ) × ℝ => fun l => (z l).2)
      (Measure.pi (fun _ : Fin m => ((P.worldLaw (policyQueryArrayLaw (J:=J) νP)).prod Instance.uniformClock).prod Instance.uniformClock))
      (Instance.clocksLaw m) := measurePreserving_pi _ _ (fun _ => measurePreserving_snd)
  exact (hTags.comp measurePreserving_snd).quasiMeasurePreserving.ae (Instance.clocks_mem_unitInterval (n:=m))

variable [NeZero m]

noncomputable def discreteAnalyticValidationError (P : Instance n) (νP : Measure PSeed) (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (d : DiscreteAnalyticData n m J TSeed PSeed) : ℝ :=
  discreteValidationError (P.worldLaw (policyQueryArrayLaw (J:=J) νP))
    (discreteValidationTimes lo hi policyEstimate (reservoirCoordinates.symm d.1.1)) (NeZero.pos m)
    (coordinateDiscreteTarget lo hi targetEstimate d.1)
    (by have h := computedDiscreteTarget_range lo hi targetEstimate (reservoirCoordinates.symm d.1.1) d.1.2
        exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1,h.2.trans (by norm_num)⟩) d.2

lemma measurable_discreteAnalyticValidationError (P : Instance n) (νP : Measure PSeed) [IsProbabilityMeasure νP]
    (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Measurable (discreteAnalyticValidationError (J:=J) P νP lo hi targetEstimate policyEstimate) := by
  let Ω := DiscreteFirstInformation n m J TSeed
  let Y := World n (PolicyQueryArray n J PSeed)
  let t := fun (p : Ω) (ω : Y) => discreteValidationTimes lo hi policyEstimate (reservoirCoordinates.symm p.1) ω
  have ht (j : Fin (J+1)) : Measurable (fun p : Ω×Y => t p.1 p.2 j) :=
    measurable_discreteValidationTimes lo hi policyEstimate hC
      (reservoirCoordinates.symm.measurable.comp (measurable_fst.comp measurable_fst)) measurable_snd j
  have hρ (p : Ω) : coordinateDiscreteTarget lo hi targetEstimate p∈Ioc (0:ℝ) 1 := by
    have h := computedDiscreteTarget_range lo hi targetEstimate (reservoirCoordinates.symm p.1) p.2
    exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1,h.2.trans (by norm_num)⟩
  exact measurable_parameterized_discreteValidationError (P.worldLaw (policyQueryArrayLaw (J:=J) νP)) t ht
    (NeZero.pos m) (coordinateDiscreteTarget lo hi targetEstimate) (measurable_coordinateDiscreteTarget lo hi targetEstimate hT) hρ

lemma discreteAnalyticValidationError_bound_ae (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∀ᵐ d ∂discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP,
      |discreteAnalyticValidationError P νP lo hi targetEstimate policyEstimate d|≤1 := by
  let Ω := DiscreteFirstInformation n m J TSeed
  let Y := World n (PolicyQueryArray n J PSeed)
  let t := fun (p : Ω) (ω : Y) => discreteValidationTimes lo hi policyEstimate (reservoirCoordinates.symm p.1) ω
  have ht (j : Fin (J+1)) : Measurable (fun p : Ω×Y => t p.1 p.2 j) :=
    measurable_discreteValidationTimes lo hi policyEstimate hC
      (reservoirCoordinates.symm.measurable.comp (measurable_fst.comp measurable_fst)) measurable_snd j
  have hρ (p : Ω) : coordinateDiscreteTarget lo hi targetEstimate p∈Ioc (0:ℝ) 1 := by
    have h := computedDiscreteTarget_range lo hi targetEstimate (reservoirCoordinates.symm p.1) p.2
    exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1,h.2.trans (by norm_num)⟩
  exact parameterized_discreteValidationError_bound_ae (discreteFirstInformationLaw P νT)
    (P.worldLaw (policyQueryArrayLaw (J:=J) νP)) t ht (NeZero.pos m) (coordinateDiscreteTarget lo hi targetEstimate) hρ

/-- Calibration moments after averaging over the actual independent
first block, target-query bank, validation and analytical tags. -/
theorem discreteAnalyticValidationError_moments (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    |∫ d,discreteAnalyticValidationError P νP lo hi targetEstimate policyEstimate d
      ∂discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP|≤1/((m:ℝ)+1) ∧
    (∫ d,discreteAnalyticValidationError P νP lo hi targetEstimate policyEstimate d^2
      ∂discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP)≤2/(m:ℝ) := by
  let Ω := DiscreteFirstInformation n m J TSeed
  let Y := World n (PolicyQueryArray n J PSeed)
  let t := fun (p : Ω) (ω : Y) => discreteValidationTimes lo hi policyEstimate (reservoirCoordinates.symm p.1) ω
  have ht (j : Fin (J+1)) : Measurable (fun p : Ω×Y => t p.1 p.2 j) :=
    measurable_discreteValidationTimes lo hi policyEstimate hC
      (reservoirCoordinates.symm.measurable.comp (measurable_fst.comp measurable_fst)) measurable_snd j
  have hρ (p : Ω) : coordinateDiscreteTarget lo hi targetEstimate p∈Ioc (0:ℝ) 1 := by
    have h := computedDiscreteTarget_range lo hi targetEstimate (reservoirCoordinates.symm p.1) p.2
    exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1,h.2.trans (by norm_num)⟩
  exact parameterized_discreteValidationError_moments (discreteFirstInformationLaw P νT)
    (P.worldLaw (policyQueryArrayLaw (J:=J) νP)) t ht (NeZero.pos m) (coordinateDiscreteTarget lo hi targetEstimate)
    (measurable_coordinateDiscreteTarget lo hi targetEstimate hT) hρ

end ProphetSecretary.Statistics.Calibration
