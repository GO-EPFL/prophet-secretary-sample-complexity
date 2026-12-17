import ProphetSecretary.Statistics.SignedTargetSecondMoment
import ProphetSecretary.Statistics.DiscreteTargetConfidence
import ProphetSecretary.Statistics.CalibratedCoefficientGrid

/-!
# Moments of the implemented discrete numerical target

The target uses only the first block and its fresh finite query bank.
The query failure bound is transported from the actual reservoir law.
At a deterministic true interval-ratio minimizer, the signed ratio error
and the count/query bad event give the paper's target-error variable.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} [NeZero m] {TSeed : Type} [MeasurableSpace TSeed]

noncomputable def coordinateDiscreteTarget (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed)
    (p : ((Fin n × Fin m) → ℝ) × (Fin (J+1) → TSeed)) : ℝ :=
  computedDiscreteTarget lo hi estimate (reservoirCoordinates.symm p.1) p.2

noncomputable def coordinateTargetQueryFailure (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed) :
    Set (((Fin n × Fin m) → ℝ) × (Fin (J+1) → TSeed)) :=
  {p | discreteTargetQueryFailure lo hi estimate (reservoirCoordinates.symm p.1,p.2)}

lemma measurable_coordinateDiscreteTarget (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2)) :
    Measurable (coordinateDiscreteTarget (J:=J) lo hi estimate) :=
  measurable_computedDiscreteTarget lo hi estimate he (reservoirCoordinates.symm.measurable.comp measurable_fst) measurable_snd

lemma measurableSet_coordinateTargetQueryFailure (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    (hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val) :
    MeasurableSet (coordinateTargetQueryFailure (J:=J) lo hi estimate) :=
  (measurableSet_discreteTargetQueryFailure lo hi estimate he hz).preimage
    ((reservoirCoordinates.symm.measurable.comp measurable_fst).prodMk measurable_snd)

lemma coordinateTargetQueryFailure_probability (P : Instance n) (ν : Measure TSeed) [IsProbabilityMeasure ν]
    (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    (hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val)
    (hConf : ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
      ν.real {s | 1/(m:ℝ)< |estimate (calibratedReservoir q) (familyCoefficient lo hi J j.val) s-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo hi J j.val)|}≤1/((m:ℝ)^2*(J+1))) :
    ((P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => ν))).real
      (coordinateTargetQueryFailure lo hi estimate)≤1/(m:ℝ)^2 := by
  have hp := (P.reservoirCoordinates_symm_measurePreserving m).prod
    (MeasurePreserving.id (Measure.pi (fun _ : Fin (J+1) => ν)))
  have hMap := congrArg ENNReal.toReal (hp.measure_preimage
    (measurableSet_discreteTargetQueryFailure lo hi estimate he hz).nullMeasurableSet)
  exact hMap.trans_le (discreteTargetQueryFailure_probability (P.reservoirLaw m) ν lo hi estimate he hz hConf)

omit [MeasurableSpace TSeed] in
lemma computedDiscreteTarget_accuracy {lo hi : ℝ} (hlo : 0<lo) (hlh : lo≤hi)
    (hJ : 0<J) (hSize : (m:ℝ)*(hi-lo)≤J) (estimate : DiscreteTargetEstimator n m TSeed)
    (q : Reservoir n m) (r : Fin (J+1) → TSeed)
    (hGood : ¬discreteTargetQueryFailure lo hi estimate (q,r)) :
    min (3/4) ((totalEmpiricalInstance (calibratedReservoir q)).intervalScalarRatio lo hi)≤computedDiscreteTarget lo hi estimate q r ∧
      computedDiscreteTarget lo hi estimate q r≤min (3/4) ((totalEmpiricalInstance (calibratedReservoir q)).intervalScalarRatio lo hi)+3/((m:ℝ)*lo) := by
  apply discreteNumericalTarget_accuracy _ (totalEmpiricalInstance_integrable _) hlo
    (fun j : Fin (J+1) => familyCoefficient lo hi J j.val) (fun _ => familyCoefficient_range hlh _ _)
    (familyCoefficient_zero lo hi J) (familyCoefficient_last lo hi hJ) (NeZero.pos m)
    (fun j hj => familyCoefficient_mesh (NeZero.pos m) hJ hSize hj)
  intro j
  apply le_of_not_gt
  intro hBad
  exact hGood ⟨j,hBad⟩

omit [MeasurableSpace TSeed] in
lemma coordinateDiscreteTarget_ge_competitive_of_good {lo hi : ℝ} (hlo : 0<lo) (hlh : lo≤hi)
    (hJ : 0<J) (hSize : (m:ℝ)*(hi-lo)≤J) (estimate : DiscreteTargetEstimator n m TSeed)
    (p : ((Fin n × Fin m) → ℝ) × (Fin (J+1) → TSeed))
    (hGood : p∉coordinateTargetQueryFailure lo hi estimate) :
    optimalCompetitiveRatio≤coordinateDiscreteTarget lo hi estimate p := by
  have h := (computedDiscreteTarget_accuracy hlo hlh hJ hSize estimate (reservoirCoordinates.symm p.1) p.2 hGood).1
  have hΓ := (totalEmpiricalInstance (calibratedReservoir (reservoirCoordinates.symm p.1))).intervalScalarRatio_bounds
    (totalEmpiricalInstance_integrable _) hlo hlh
  exact (le_min optimalCompetitiveRatio_le_threeQuarters hΓ.1).trans h

/-- The implemented target's expected lower bound loses only its
fresh target-query failure probability. -/
theorem coordinateDiscreteTarget_mean_lower (P : Instance n) (ν : Measure TSeed) [IsProbabilityMeasure ν]
    {lo hi : ℝ} (hlo : 0<lo) (hlh : lo≤hi) (hJ : 0<J) (hSize : (m:ℝ)*(hi-lo)≤J)
    (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    (hConf : ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
      ν.real {s | 1/(m:ℝ)< |estimate (calibratedReservoir q) (familyCoefficient lo hi J j.val) s-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo hi J j.val)|}≤1/((m:ℝ)^2*(J+1))) :
    optimalCompetitiveRatio-1/(m:ℝ)^2≤∫ p,coordinateDiscreteTarget lo hi estimate p
      ∂(P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => ν)) := by
  let μ := (P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => ν))
  let B := coordinateTargetQueryFailure (J:=J) lo hi estimate
  have hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val := fun j => hlo.le.trans (familyCoefficient_range hlh _ _).1
  have hB : MeasurableSet B := measurableSet_coordinateTargetQueryFailure lo hi estimate he hz
  have hρI : Integrable (coordinateDiscreteTarget (J:=J) lo hi estimate) μ := by
    apply Integrable.of_bound (measurable_coordinateDiscreteTarget lo hi estimate he).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun p => by
      have hp := computedDiscreteTarget_range lo hi estimate (reservoirCoordinates.symm p.1) p.2
      change coordinateDiscreteTarget lo hi estimate p∈Icc (1/2:ℝ) (3/4) at hp
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [hp.1] : 0≤coordinateDiscreteTarget lo hi estimate p)]
      exact hp.2.trans (by norm_num)
  have hFlag : Integrable (fun p => if p∈B then (1:ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite hB measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun p => by split_ifs <;> norm_num))
  have hFlagMean : (∫ p,if p∈B then (1:ℝ) else 0 ∂μ)=μ.real B := by
    simpa only [Set.indicator_apply,Pi.one_apply] using integral_indicator_one (μ:=μ) hB
  have hPoint (p) : optimalCompetitiveRatio-(if p∈B then 1 else 0)≤coordinateDiscreteTarget lo hi estimate p := by
    by_cases hBad : p∈B
    · rw [if_pos hBad]
      have hp := (computedDiscreteTarget_range lo hi estimate (reservoirCoordinates.symm p.1) p.2).1
      change 1/2≤coordinateDiscreteTarget lo hi estimate p at hp
      linarith [optimalCompetitiveRatio_le_one]
    · rw [if_neg hBad,sub_zero]
      exact coordinateDiscreteTarget_ge_competitive_of_good hlo hlh hJ hSize estimate p hBad
  have h := integral_mono ((integrable_const optimalCompetitiveRatio).sub hFlag) hρI hPoint
  simp only [Pi.sub_apply] at h
  rw [integral_sub (f:=fun _ => optimalCompetitiveRatio) (g:=fun p => if p∈B then 1 else 0)
    (integrable_const _) hFlag,integral_const,probReal_univ,one_smul,hFlagMean] at h
  exact (sub_le_sub_left (coordinateTargetQueryFailure_probability P ν lo hi estimate he hz hConf) _).trans h

omit [MeasurableSpace TSeed] in
/-- At the deterministic true minimizing coefficient, the explicit
signed target error bounds the implemented target on every outcome. -/
theorem coordinateDiscreteTarget_error_dominates (P : Instance n)
    (_hP : Integrable Instance.maximum P.valuesLaw) {lo hi zstar : ℝ}
    (hlo : 0<lo) (hlh : lo≤hi) (hzstar : zstar∈Icc lo hi)
    (hMin : P.intervalScalarRatio lo hi=P.durationScalarRatio zstar)
    (hJ : 0<J) (hSize : (m:ℝ)*(hi-lo)≤J) (estimate : DiscreteTargetEstimator n m TSeed)
    (p : ((Fin n × Fin m) → ℝ) × (Fin (J+1) → TSeed)) :
    coordinateDiscreteTarget lo hi estimate p-P.intervalScalarRatio lo hi≤
      targetSignedError P lo zstar (targetErrorBadEvent m (coordinateTargetQueryFailure lo hi estimate)) p := by
  rw [hMin]
  apply targetSignedError_dominates P hlo hzstar.1 p
    (computedDiscreteTarget_range lo hi estimate (reservoirCoordinates.symm p.1) p.2).2
  intro hGood
  have hNot := not_or.mp hGood
  have hCount : empiricalPositiveCount p.1≤calibratedCountCutoff m := le_of_not_gt hNot.1
  have hY : calibratedReservoir (reservoirCoordinates.symm p.1)=reservoirCoordinates.symm p.1 := by
    unfold calibratedReservoir
    simpa only [MeasurableEquiv.apply_symm_apply] using if_pos hCount
  have hAcc := (computedDiscreteTarget_accuracy hlo hlh hJ hSize estimate (reservoirCoordinates.symm p.1) p.2 hNot.2).2
  rw [hY] at hAcc
  have hRef := (trainingInstance p.1).intervalScalarRatio_le_at (totalEmpiricalInstance_integrable _) hlo hzstar
  exact hAcc.trans (add_le_add ((min_le_right _ _).trans hRef) (le_refl (3/((m:ℝ)*lo))))

/-- Actual mean and second-moment bounds for the target-error variable
on the first-block / fresh target-query bank law. -/
theorem coordinateDiscreteTarget_error_moments (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ))
    (ν : Measure TSeed) [IsProbabilityMeasure ν] {lo hi zstar : ℝ}
    (hlo : 0<lo) (hlh : lo≤hi) (hzstar : zstar∈Icc lo hi)
    (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    (hConf : ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
      ν.real {s | 1/(m:ℝ)< |estimate (calibratedReservoir q) (familyCoefficient lo hi J j.val) s-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo hi J j.val)|}≤1/((m:ℝ)^2*(J+1))) :
    let μ := (P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => ν))
    let E := targetErrorBadEvent m (coordinateTargetQueryFailure (J:=J) lo hi estimate)
    (∫ p,targetSignedError P lo zstar E p ∂μ)≤
        targetSignedErrorMeanConstant lo hi*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) ∧
      (∫ p,targetSignedError P lo zstar E p^2 ∂μ)≤targetSignedErrorSecondMomentConstant lo/(m:ℝ) := by
  have hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val := fun j => hlo.le.trans (familyCoefficient_range hlh _ _).1
  have hB := measurableSet_coordinateTargetQueryFailure lo hi estimate he hz
  have hQuery := coordinateTargetQueryFailure_probability P ν lo hi estimate he hz hConf
  have hBad := targetErrorBadEvent_probability P hm hCount (Measure.pi (fun _ : Fin (J+1) => ν)) hB hQuery
  have hE := measurableSet_targetErrorBadEvent hB
  exact ⟨targetSignedError_mean P hcap hlo hlh hzstar _ hE hBad,
    targetSignedError_secondMoment P hcap hlo hzstar.1 _ hE hBad⟩

end ProphetSecretary.Statistics.Calibration
