import ProphetSecretary.FixedHorizon.RuntimeFamily
import ProphetSecretary.FixedHorizon.ValidationLearner
import ProphetSecretary.Statistics.KeyCalibrationQueryExecution

/-! # Instantiating both query procedures with counted independent-key recursion -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics
variable {T : Type}

def target [NeZero m] (lo shift : ℝ) (estimate : DiscreteTargetEstimator n m T) :
    Reservoir n m × (Fin (J+1) → T) → ℝ :=
  fun p => computedDiscreteTarget lo (1/4) estimate p.1 p.2 - shift

lemma target_measurable [NeZero m] [MeasurableSpace T] (lo shift : ℝ)
    (estimate : DiscreteTargetEstimator n m T)
    (he : Measurable (fun p : Reservoir n m × (ℝ × T) => estimate p.1 p.2.1 p.2.2)) :
    Measurable (target (J:=J) lo shift estimate) :=
  (measurable_computedDiscreteTarget lo (1/4) estimate he measurable_fst measurable_snd).sub_const _

lemma target_range [NeZero m] (lo : ℝ) {shift : ℝ} (hshift : shift ∈ Ico (0:ℝ) (1/2))
    (estimate : DiscreteTargetEstimator n m T) (p : Reservoir n m × (Fin (J+1) → T)) :
    target lo shift estimate p ∈ Ioc (0:ℝ) (3/4) := by
  have h := computedDiscreteTarget_range lo (1/4) estimate p.1 p.2
  unfold target
  exact ⟨by linarith only [h.1,hshift.2],by linarith only [h.2,hshift.1]⟩

variable [NeZero n] [NeZero m]

abbrev TargetSeed (n m J : ℕ) [NeZero m] (hJ : 0 < J) :=
  CalibrationKeyPlannerSeed n m (1/(m:ℝ)) (discreteTargetFailureBudget m J)
    (discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ)

abbrev PolicySeed (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  CalibrationKeyPlannerSeed n m (discretePolicyAccuracy m (lo/2)) (discretePolicyFailureBound n m J)
    (discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ)

def targetLaw (n m J : ℕ) [NeZero m] (hJ : 0 < J) : Measure (TargetSeed n m J hJ) :=
  calibrationKeyPlannerSeedLaw n m _ _ (discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ)

def policyLaw (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :
    Measure (PolicySeed n m J lo hJ) :=
  calibrationKeyPlannerSeedLaw n m _ _ (discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ)

instance targetLaw_probability (n m J : ℕ) [NeZero m] (hJ : 0 < J) :
    IsProbabilityMeasure (targetLaw n m J hJ) := by unfold targetLaw; infer_instance

instance policyLaw_probability (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :
    IsProbabilityMeasure (policyLaw n m J lo hJ) := by unfold policyLaw; infer_instance

def targetEstimate (n m J : ℕ) [NeZero m] (hJ : 0 < J) : DiscreteTargetEstimator n m (TargetSeed n m J hJ) :=
  calibrationKeyTargetCall (1/(m:ℝ)) _ (discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ)

def policyEstimate (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :
    ContinuationEstimator n m (PolicySeed n m J lo hJ) :=
  calibrationKeyPlannerCall (discretePolicyAccuracy m (lo/2)) _
    (discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ)

omit [NeZero n] in
lemma targetEstimate_measurable (hJ : 0 < J) :
    Measurable (fun p : Reservoir n m × (ℝ × TargetSeed n m J hJ) =>
      targetEstimate n m J hJ p.1 p.2.1 p.2.2) :=
  measurable_calibrationKeyTargetCall (1/(m:ℝ)) _ (discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ)

lemma policyEstimate_measurable (lo : ℝ) (hJ : 0 < J) :
    Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PolicySeed n m J lo hJ))) =>
      policyEstimate n m J lo hJ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  measurable_calibrationKeyPlannerCall (discretePolicyAccuracy m (lo/2)) _
    (discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ)

omit [NeZero n] in
theorem target_confidence (hm : 2 ≤ m) (hJ : 0 < J) (q : Reservoir n m)
    (hq : ∀ i l, q i l ∈ Icc (0:ℝ) 1) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 4) :
    (targetLaw n m J hJ).real {s | 1/(m:ℝ) < |targetEstimate n m J hJ (calibratedReservoir q) z s -
      optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 z|} ≤ 1/((m:ℝ)^2*(J+1)) :=
  calibrationKeyTargetCall_correct _ _ (inverseSampleAccuracy_mem m hm)
    (discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ)
    _ (calibratedReservoir_unit q hq)
    ((calibratedReservoir_design_count q).trans (calibratedCountCutoff_le_targetCountCutoff _)) z hz

theorem policy_confidence {lo : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hJ : 0 < J)
    (q : Reservoir n m) (hq : ∀ i l, q i l ∈ Icc (0:ℝ) 1)
    (A : Finset (Fin n)) (u z : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 4) :
    (policyLaw n m J lo hJ).real {s | discretePolicyAccuracy m (lo/2) <
      |policyEstimate n m J lo hJ (calibratedReservoir q) A u z s -
      (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|} ≤
      discretePolicyFailureBound n m J :=
  calibrationKeyPlannerCall_correct _ _
    (discretePolicyAccuracy_mem m (NeZero.pos m) (half_pos hlo) (by linarith))
    (discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ)
    _ (calibratedReservoir_unit q hq)
    ((calibratedReservoir_design_count q).trans (calibratedCountCutoff_le_targetCountCutoff _)) A u z hu hz

def learner (n m J : ℕ) [NeZero n] [NeZero m] (lo d s width mix shift : ℝ) (hJ : 0 < J) :
    Learner n (2*m) :=
  Validation.learner (J:=J) (family lo d s width mix (policyEstimate n m J lo hJ))
    (target (J:=J) lo shift (targetEstimate n m J hJ))
    (family_measurable lo d s width mix _ (policyEstimate_measurable lo hJ))
    (target_measurable lo shift _ (targetEstimate_measurable hJ))
    (Measure.pi (fun _ : Fin (J+1) => targetLaw n m J hJ)) (runLaw (policyLaw n m J lo hJ))

end

end ProphetSecretary.FixedHorizon.Runtime
