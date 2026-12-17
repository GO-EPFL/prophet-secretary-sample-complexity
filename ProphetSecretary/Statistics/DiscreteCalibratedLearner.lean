import ProphetSecretary.Statistics.DiscretePolicyFamily
import ProphetSecretary.Statistics.DiscreteNumericalTarget
import ProphetSecretary.Statistics.DiscreteValidation
import ProphetSecretary.Statistics.CalibratedTrainingBlocks
import ProphetSecretary.Model.ComputedSampling

/-!
# The two-block discrete calibrated learner

The first block and target-query seeds determine the target. The second
block, independent clocks, query arrays and uniform comparison coins
determine one policy index. Online execution uses that fixed index and
a fresh query array. All decisions use the current causal observation
history, including previously observed zero-valued identities.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type}

abbrev DiscreteTargetEstimator (n m : ℕ) (TSeed : Type) := Reservoir n m → ℝ → TSeed → ℝ

abbrev DiscreteValidationAux (n m J : ℕ) (PSeed : Type) :=
  Fin m → ((Fin n → ℝ) × (PolicyQueryArray n J PSeed × ℝ))
abbrev DiscreteCalibratedSeed (n m J : ℕ) (TSeed PSeed : Type) :=
  (Fin (J+1) → TSeed) × (DiscreteValidationAux n m J PSeed × PolicyQueryArray n J PSeed)
abbrev DiscretePreparation (n m J : ℕ) := Reservoir n m × Fin (J+1)

noncomputable def discreteCalibratedSeedLaw [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) : Measure (DiscreteCalibratedSeed n m J TSeed PSeed) :=
  (Measure.pi (fun _ : Fin (J+1) => νT)).prod
    ((Measure.pi (fun _ : Fin m => (Instance.clocksLaw n).prod
      ((policyQueryArrayLaw (n := n) (J := J) νP).prod Instance.uniformClock))).prod (policyQueryArrayLaw νP))

instance [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    IsProbabilityMeasure (discreteCalibratedSeedLaw (n := n) (m := m) (J := J) νT νP) := by
  unfold discreteCalibratedSeedLaw
  infer_instance

noncomputable def computedDiscreteTarget [NeZero m] (lo hi : ℝ)
    (estimate : DiscreteTargetEstimator n m TSeed) (q : Reservoir n m) (r : Fin (J+1) → TSeed) : ℝ :=
  discreteNumericalTarget (totalEmpiricalInstance (calibratedReservoir q)).expectedMaximum
    (fun j => familyCoefficient lo hi J j.val) m
    (fun j => estimate (calibratedReservoir q) (familyCoefficient lo hi J j.val) (r j))

lemma computedDiscreteTarget_range [NeZero m] (lo hi : ℝ)
    (estimate : DiscreteTargetEstimator n m TSeed) (q : Reservoir n m) (r : Fin (J+1) → TSeed) :
    computedDiscreteTarget lo hi estimate q r∈Icc (1/2:ℝ) (3/4) := discreteNumericalTarget_range _ _ _ _

noncomputable def discreteValidationTimes (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (ω : World n (PolicyQueryArray n J PSeed)) (j : Fin (J+1)) : ℝ :=
  (discreteFamilyPolicy lo hi estimate j).stoppingTime (q,ω.2.2) Finset.univ ω.1
    (fun i => unitRemaining (1-ω.2.1 i))

lemma discreteValidationTimes_range (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (ω : World n (PolicyQueryArray n J PSeed)) (j : Fin (J+1)) :
    discreteValidationTimes lo hi estimate q ω j∈Icc (0:ℝ) 1 :=
  ⟨Policy.stoppingTime_nonneg _ _ _ _ _ (fun _ => (unitRemaining_range _).1),Policy.stoppingTime_le_one _ _ _ _ _⟩

lemma discreteValidationTimes_monotone {lo hi : ℝ} (hlh : lo≤hi)
    (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m)
    (ω : World n (PolicyQueryArray n J PSeed)) : Monotone (discreteValidationTimes lo hi estimate q ω) :=
  fun _ _ hjk => discreteFamilyPolicy_stoppingTime_mono hlh estimate hjk _ _ _ _

noncomputable def discreteValidationCategories (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (v : Fin m → Fin n → ℝ) (r : DiscreteValidationAux n m J PSeed) : Fin m → Fin (J+2) :=
  fun l => orderedDurationIndex
    (discreteValidationTimes lo hi estimate q (v l,(r l).1,(r l).2.1)) (r l).2.2

noncomputable def prepareDiscreteCalibration [NeZero m] (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (p : Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed) : DiscretePreparation n m J :=
  let data := trainingAndValidation p.1
  let q := reservoirCoordinates.symm data.1
  let ρ := computedDiscreteTarget lo hi targetEstimate q p.2.1
  (q,discreteSelectedPolicyIndex (discreteValidationCategories lo hi policyEstimate q data.2 p.2.2.1) ρ)

noncomputable def discreteSamplePolicy [NeZero m] (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed) :
    Policy (Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed) n where
  decide p t i x H :=
    let prep := prepareDiscreteCalibration lo hi targetEstimate policyEstimate p
    (discreteFamilyPolicy lo hi policyEstimate prep.2).decide (prep.1,p.2.2.2) t i x H

set_option maxHeartbeats 800000 in
lemma measurable_computedDiscreteTarget [MeasurableSpace TSeed] [NeZero m]
    (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    {Ω : Type*} [MeasurableSpace Ω] {q : Ω → Reservoir n m} {r : Ω → Fin (J+1) → TSeed}
    (hq : Measurable q) (hr : Measurable r) :
    Measurable (fun p => computedDiscreteTarget lo hi estimate (q p) (r p)) := by
  have hQ : Measurable (fun p : Ω => calibratedReservoir (q p)) := measurable_calibratedReservoir.comp hq
  have hM : Measurable (fun p : Ω => (totalEmpiricalInstance (calibratedReservoir (q p))).expectedMaximum) :=
    measurable_totalEmpirical_expectedMaximum
    (fun i l => (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hQ))
  have hV : Measurable (fun p => fun j : Fin (J+1) =>
      estimate (calibratedReservoir (q p)) (familyCoefficient lo hi J j.val) (r p j)) := by
    apply measurable_pi_lambda
    intro j
    exact he.comp (hQ.prodMk (measurable_const.prodMk ((measurable_pi_apply j).comp hr)))
  exact (measurable_discreteNumericalTarget (fun j : Fin (J+1) => familyCoefficient lo hi J j.val) m).comp (hM.prodMk hV)

lemma measurable_discreteValidationTimes [MeasurableSpace PSeed]
    (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {Ω : Type*} [MeasurableSpace Ω] {q : Ω → Reservoir n m} {ω : Ω → World n (PolicyQueryArray n J PSeed)}
    (hq : Measurable q) (hω : Measurable ω) (j : Fin (J+1)) :
    Measurable (fun p => discreteValidationTimes lo hi estimate (q p) (ω p) j) :=
  Policy.measurable_stoppingTime _ (discreteFamilyPolicy_isMeasurable lo hi estimate he j)
    (hq.prodMk (measurable_snd.comp (measurable_snd.comp hω)))
    (fun i => (measurable_pi_apply i).comp (measurable_fst.comp hω))
    (fun i => (continuous_unitRemaining.comp (continuous_const.sub continuous_id)).measurable.comp
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp hω)))) Finset.univ

set_option maxHeartbeats 800000 in
lemma measurable_prepareDiscreteCalibration [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Measurable (prepareDiscreteCalibration (J := J) lo hi targetEstimate policyEstimate) := by
  let Ω := Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed
  have hData := (trainingAndValidation_measurePreserving (m := m) (zeroInstance n)).measurable.comp
    (measurable_fst : Measurable (Prod.fst : Ω → Reservoir n (2*m)))
  have hQ : Measurable (fun p : Ω => reservoirCoordinates.symm (trainingAndValidation p.1).1) :=
    reservoirCoordinates.symm.measurable.comp (measurable_fst.comp hData)
  have hRT : Measurable (fun p : Ω => p.2.1) := by fun_prop
  have hRho := measurable_computedDiscreteTarget lo hi targetEstimate hT hQ hRT
  have hCat : Measurable (fun p : Ω => discreteValidationCategories lo hi policyEstimate
      (reservoirCoordinates.symm (trainingAndValidation p.1).1) (trainingAndValidation p.1).2 p.2.2.1) := by
    apply measurable_pi_lambda
    intro l
    apply measurable_orderedDurationIndex
    · intro j
      have hClock : Measurable (fun p : Ω => (p.2.2.1 l).1) := by fun_prop
      have hQuery : Measurable (fun p : Ω => (p.2.2.1 l).2.1) := by fun_prop
      have hWorld : Measurable (fun p : Ω => ((trainingAndValidation p.1).2 l,(p.2.2.1 l).1,(p.2.2.1 l).2.1)) :=
        ((measurable_pi_apply l).comp (measurable_snd.comp hData)).prodMk (hClock.prodMk hQuery)
      exact measurable_discreteValidationTimes lo hi policyEstimate hC hQ hWorld j
    · fun_prop
  have hFinal := hQ.prodMk (measurable_discreteSelectedPolicyIndex.comp (hCat.prodMk hRho))
  convert hFinal using 1
  funext p
  rfl

set_option maxHeartbeats 800000 in
lemma discreteSamplePolicy_isMeasurable [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    (discreteSamplePolicy (J := J) lo hi targetEstimate policyEstimate).IsMeasurable := by
  let Ω := (Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed) × (ℝ × (Fin n × (ℝ × History n)))
  let E := (Reservoir n m × PolicyQueryArray n J PSeed) × (ℝ × (Fin n × (ℝ × History n)))
  have hPrep : Measurable (fun p : Ω => prepareDiscreteCalibration lo hi targetEstimate policyEstimate p.1) :=
    (measurable_prepareDiscreteCalibration lo hi targetEstimate policyEstimate hT hC).comp measurable_fst
  have hEval : Measurable (fun p : Fin (J+1) × E =>
      (discreteFamilyPolicy lo hi policyEstimate p.1).decide p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
    measurable_from_prod_countable_right (fun j => discreteFamilyPolicy_isMeasurable lo hi policyEstimate hC j)
  have hInput : Measurable (fun p : Ω => ((prepareDiscreteCalibration lo hi targetEstimate policyEstimate p.1).2,
      (((prepareDiscreteCalibration lo hi targetEstimate policyEstimate p.1).1,p.1.2.2.2),p.2))) :=
    (measurable_snd.comp hPrep).prodMk (((measurable_fst.comp hPrep).prodMk (by fun_prop)).prodMk measurable_snd)
  change Measurable (fun p : Ω => (discreteSamplePolicy lo hi targetEstimate policyEstimate).decide
    p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hFinal := hEval.comp hInput
  convert hFinal using 1
  funext p
  rfl

noncomputable def discreteLearnerCore [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) : Learner n (2*m) :=
  Learner.ofComputedSamplePolicy (DiscreteCalibratedSeed n m J TSeed PSeed) (discreteCalibratedSeedLaw νT νP)
    (discreteSamplePolicy lo hi targetEstimate policyEstimate)
    (discreteSamplePolicy_isMeasurable lo hi targetEstimate policyEstimate hT hC)

/-- Exactly two blocks are requested on every training outcome. -/
lemma discreteLearnerCore_requests_eq [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (y : Reservoir n (2*m)) (r : DiscreteCalibratedSeed n m J TSeed PSeed) (i : Fin n) :
    requests (trainingTranscript (discreteLearnerCore (J := J) lo hi νT νP targetEstimate policyEstimate hT hC).request r y) i=2*m :=
  Learner.ofComputedSamplePolicy_requests_eq _ _ _ _ y r i

end ProphetSecretary.Statistics.Calibration
