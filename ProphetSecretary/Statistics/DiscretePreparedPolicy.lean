import ProphetSecretary.Statistics.DiscreteCalibratedLaw

/-!
# Offline preparation and a fresh online policy

Only the first block, target queries and validation profiles determine
the prepared empirical data and policy index. The independent online
query array is retained as a separate product factor.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type}

abbrev DiscreteFirstInformation (n m J : ℕ) (TSeed : Type) :=
  ((Fin n × Fin m) → ℝ) × (Fin (J+1) → TSeed)
abbrev DiscreteOfflineData (n m J : ℕ) (TSeed PSeed : Type) :=
  DiscreteFirstInformation n m J TSeed × (Fin m → World n (PolicyQueryArray n J PSeed) × ℝ)

noncomputable def discreteOfflineDataLaw [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed) : Measure (DiscreteOfflineData n m J TSeed PSeed) :=
  ((P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => νT))).prod
    (Measure.pi (fun _ : Fin m => (P.worldLaw (policyQueryArrayLaw (J := J) νP)).prod Instance.uniformClock))

instance [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    IsProbabilityMeasure (discreteOfflineDataLaw (m := m) (J := J) P νT νP) := by
  unfold discreteOfflineDataLaw
  infer_instance

def splitDiscreteOfflineOnline (p : Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed) :
    DiscreteOfflineData n m J TSeed PSeed × PolicyQueryArray n J PSeed :=
  (((discreteCalibratedExperiment p).1,(discreteCalibratedExperiment p).2.1),(discreteCalibratedExperiment p).2.2)

lemma splitDiscreteOfflineOnline_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    MeasurePreserving (splitDiscreteOfflineOnline (n := n) (m := m) (J := J))
      ((P.reservoirLaw (2*m)).prod (discreteCalibratedSeedLaw νT νP))
      ((discreteOfflineDataLaw P νT νP).prod (policyQueryArrayLaw νP)) :=
  ((measurePreserving_prodAssoc
    ((P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => νT)))
    (Measure.pi (fun _ : Fin m => (P.worldLaw (policyQueryArrayLaw (J := J) νP)).prod Instance.uniformClock))
    (policyQueryArrayLaw (n := n) (J := J) νP)).symm MeasurableEquiv.prodAssoc).comp
      (discreteCalibratedExperiment_measurePreserving P νT νP)

def discreteOfflineEmpiricalBlock (d : DiscreteOfflineData n m J TSeed PSeed) : Reservoir n m :=
  reservoirCoordinates.symm d.1.1

noncomputable def discreteOfflineTarget [NeZero m] (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) : ℝ :=
  computedDiscreteTarget lo hi estimate (discreteOfflineEmpiricalBlock d) d.1.2

noncomputable def discreteOfflineCategories (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) : Fin m → Fin (J+2) :=
  fun l => orderedDurationIndex (discreteValidationTimes lo hi estimate (discreteOfflineEmpiricalBlock d) (d.2 l).1) (d.2 l).2

noncomputable def discreteOfflinePrepare [NeZero m] (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) : DiscretePreparation n m J :=
  (discreteOfflineEmpiricalBlock d,discreteSelectedPolicyIndex (discreteOfflineCategories lo hi policyEstimate d)
    (discreteOfflineTarget lo hi targetEstimate d))

lemma discreteOfflinePrepare_eq [NeZero m] (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (p : Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed) :
    discreteOfflinePrepare lo hi targetEstimate policyEstimate (splitDiscreteOfflineOnline p).1=
      prepareDiscreteCalibration lo hi targetEstimate policyEstimate p := rfl

lemma measurable_discreteOfflineEmpiricalBlock [MeasurableSpace TSeed] [MeasurableSpace PSeed] :
    Measurable (discreteOfflineEmpiricalBlock (n := n) (m := m) (J := J) (TSeed := TSeed) (PSeed := PSeed)) :=
  reservoirCoordinates.symm.measurable.comp (measurable_fst.comp measurable_fst)

lemma measurable_discreteOfflinePrepare [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Measurable (discreteOfflinePrepare (J := J) lo hi targetEstimate policyEstimate) := by
  let Ω := DiscreteOfflineData n m J TSeed PSeed
  have hQ : Measurable (discreteOfflineEmpiricalBlock (n := n) (m := m) (J := J) (TSeed := TSeed) (PSeed := PSeed)) :=
    measurable_discreteOfflineEmpiricalBlock
  have hRT : Measurable (fun d : Ω => d.1.2) := by fun_prop
  have hRho := measurable_computedDiscreteTarget lo hi targetEstimate hT hQ hRT
  have hCat : Measurable (discreteOfflineCategories lo hi policyEstimate (J := J) (TSeed := TSeed)) := by
    apply measurable_pi_lambda
    intro l
    apply measurable_orderedDurationIndex
    · intro j
      exact measurable_discreteValidationTimes lo hi policyEstimate hC hQ (by fun_prop) j
    · fun_prop
  have h := hQ.prodMk (measurable_discreteSelectedPolicyIndex.comp (hCat.prodMk hRho))
  convert h using 1
  funext d
  rfl

noncomputable def preparedDiscretePolicy (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (p : DiscretePreparation n m J) : Policy (PolicyQueryArray n J PSeed) n where
  decide r t i x H := (discreteFamilyPolicy lo hi estimate p.2).decide (p.1,r) t i x H

lemma preparedDiscretePolicy_isMeasurable [MeasurableSpace PSeed]
    (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) (p : DiscretePreparation n m J) :
    (preparedDiscretePolicy lo hi estimate p).IsMeasurable := by
  let Ω := PolicyQueryArray n J PSeed × (ℝ × (Fin n × (ℝ × History n)))
  have hMap : Measurable (fun z : Ω => ((p.1,z.1),z.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact (discreteFamilyPolicy_isMeasurable lo hi estimate he p.2).comp hMap

@[simp] lemma preparedDiscretePolicy_accepts_cap (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (p : DiscretePreparation n m J) (r) (t) (i) (H) :
    (preparedDiscretePolicy lo hi estimate p).decide r t i 1 H=true := by
  exact discreteFamilyPolicy_accepts_cap lo hi estimate p.2 _ _ _ _

@[simp] lemma preparedDiscretePolicy_rejects_zero (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (p : DiscretePreparation n m J) (r) (t) (i) (H) :
    (preparedDiscretePolicy lo hi estimate p).decide r t i 0 H=false := by
  exact discreteFamilyPolicy_rejects_zero lo hi estimate p.2 _ _ _ _

end ProphetSecretary.Statistics.Calibration
