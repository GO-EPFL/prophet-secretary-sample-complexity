import ProphetSecretary.Statistics.CalibratedPolicyFamily
import ProphetSecretary.Statistics.CalibratedInput
import ProphetSecretary.Statistics.EmpiricalPlannerInstance

/-!
# The numerical family for discrete calibration

The first block is retained on the positive-count event and replaced by
zero rows otherwise. Every policy uses the same cumulative continuation
thresholds. Zero observations still update the history and the arrival
position used to address fresh query randomness.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} {PSeed : Type*}

noncomputable def calibratedReservoir (y : Reservoir n m) : Reservoir n m :=
  if empiricalPositiveCount (reservoirCoordinates y)≤calibratedCountCutoff m then y else fun _ _ => 0

lemma measurable_calibratedReservoir : Measurable (calibratedReservoir (n := n) (m := m)) :=
  Measurable.ite (measurableSet_le (measurable_empiricalPositiveCount.comp reservoirCoordinates.measurable)
    measurable_const) measurable_id measurable_const

lemma calibratedReservoir_instance [NeZero m] (y : Reservoir n m) :
    trainingInstance (reservoirCoordinates (calibratedReservoir y))=calibratedInput (reservoirCoordinates y) := by
  unfold calibratedReservoir calibratedInput
  split_ifs
  · rfl
  · apply Instance.eq_of_law_eq
    funext i
    change empiricalLaw (fun _ : Fin m => max 0 (0:ℝ))=Measure.dirac 0
    simpa only [max_self] using (empiricalLaw_constant_zero (r := m))

lemma calibratedReservoir_positiveCount [NeZero m] (y : Reservoir n m) :
    empiricalPositiveCount (reservoirCoordinates (calibratedReservoir y))≤calibratedCountCutoff m := by
  rw [empiricalPositiveCount_eq,calibratedReservoir_instance]
  exact calibratedInput_positiveCount _

noncomputable def discreteFamilyPolicy (zlo zhi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (j : Fin (J+1)) : Policy (Reservoir n m × PolicyQueryArray n J PSeed) n where
  decide p t i x H :=
    (cappedHistoryThresholdPolicy (familyThreshold zlo zhi estimate j)).decide (calibratedReservoir p.1,p.2) t i x H

@[simp] lemma discreteFamilyPolicy_accepts_cap (zlo zhi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (j : Fin (J+1)) (p) (t) (i) (H) : (discreteFamilyPolicy zlo zhi estimate j).decide p t i 1 H=true := by
  simp only [discreteFamilyPolicy,cappedHistoryThresholdPolicy_accepts_cap]

@[simp] lemma discreteFamilyPolicy_rejects_zero (zlo zhi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (j : Fin (J+1)) (p) (t) (i) (H) : (discreteFamilyPolicy zlo zhi estimate j).decide p t i 0 H=false := by
  simp only [discreteFamilyPolicy,cappedHistoryThresholdPolicy_rejects_zero]

lemma discreteFamilyPolicy_isMeasurable [MeasurableSpace PSeed] (zlo zhi : ℝ)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) (j : Fin (J+1)) :
    (discreteFamilyPolicy zlo zhi estimate j).IsMeasurable := by
  let Ω := (Reservoir n m × PolicyQueryArray n J PSeed) × (ℝ × (Fin n × (ℝ × History n)))
  have hFamily := cappedHistoryThresholdPolicy_isMeasurable (familyThreshold zlo zhi estimate j)
    (measurable_familyThreshold zlo zhi estimate he j (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop))
  have hMap : Measurable (fun q : Ω => ((calibratedReservoir q.1.1,q.1.2),q.2)) :=
    ((measurable_calibratedReservoir.comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)
  exact hFamily.comp hMap

/-- Duration ordering uses the same query array at every coefficient.
It does not assert deletion monotonicity of numerical thresholds. -/
lemma discreteFamilyPolicy_stoppingTime_mono {zlo zhi : ℝ} (hz : zlo≤zhi)
    (estimate : ContinuationEstimator n m PSeed) {j k : Fin (J+1)} (hjk : j≤k)
    (p : Reservoir n m × PolicyQueryArray n J PSeed) (D : Finset (Fin n)) (x u : Fin n → ℝ) :
    (discreteFamilyPolicy zlo zhi estimate j).stoppingTime p D x u≤
      (discreteFamilyPolicy zlo zhi estimate k).stoppingTime p D x u := by
  exact cappedHistoryThresholdPolicy_stoppingTime_mono _ _ (calibratedReservoir p.1,p.2) D x u
    (fun _ _ => familyThreshold_mono hz estimate hjk _ _ _ _)

end ProphetSecretary.Statistics.Calibration
