import ProphetSecretary.Statistics.DiscreteAnalyticExperiment
import ProphetSecretary.Statistics.DiscreteCalibrationMaster
import ProphetSecretary.Statistics.CalibrationMasterPointwise

/-!
# The discrete reward master inequality on the actual experiment

The analytical tags do not affect the prepared policy. The only extra
left-category duration cost is paid by the deterministic reward endpoint
gap. The signed target error is defined at the fixed true ratio minimizer.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} [NeZero m] {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed]

omit [MeasurableSpace TSeed] in
lemma discreteAnalytic_reward_master_point (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (hM : P.expectedMaximum≤1)
    {μ lo zstar : ℝ} (hμ : 0<μ) (hlo : 0<lo) (hlh : lo≤1/4) (hμM : μ≤P.expectedMaximum)
    (hzstar : zstar∈Icc lo (1/4:ℝ))
    (hMin : P.intervalScalarRatio lo (1/4)=P.durationScalarRatio zstar)
    (hBoundary : lo≤(μ/2)*normalizedScalarGap P (1/(1+lo)))
    (hJ : 0<J) (hSize : (m:ℝ)*(1/4-lo)≤J)
    (νP : Measure PSeed) [IsProbabilityMeasure νP]
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (d : DiscreteAnalyticData n m J TSeed PSeed) (hTags : ∀ l,(d.2 l).2∈Icc (0:ℝ) 1) :
    let a := eraseDiscreteAnalyticTags d
    let Z := discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate a
    let π := conditionalDiscretePolicy νP lo (1/4) targetEstimate policyEstimate hC a
    let g := discreteAnalyticValidationError P νP lo (1/4) targetEstimate policyEstimate d
    let ξ := targetSignedError P lo zstar (targetErrorBadEvent m (coordinateTargetQueryFailure (J:=J) lo (1/4) targetEstimate)) d.1
    (μ/2)*normalizedScalarGap P (normalizedCoefficient Z)-discreteOfflineRegret P νP lo (1/4) targetEstimate policyEstimate hC a-Z*(g+ξ)≤
      π.expectedReward P-optimalCompetitiveRatio*P.expectedMaximum := by
  let a := eraseDiscreteAnalyticTags d
  let q := discreteOfflineEmpiricalBlock a
  let ρ := coordinateDiscreteTarget lo (1/4) targetEstimate d.1
  let c := discreteSelectedCategory (fun l => orderedDurationIndex
    (discreteValidationTimes lo (1/4) policyEstimate q (d.2 l).1.1) (d.2 l).1.2) ρ
  let Z := discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate a
  let π := conditionalDiscretePolicy (J:=J) νP lo (1/4) targetEstimate policyEstimate hC a
  let g := discreteAnalyticValidationError P νP lo (1/4) targetEstimate policyEstimate d
  let ξ := targetSignedError P lo zstar (targetErrorBadEvent m (coordinateTargetQueryFailure (J:=J) lo (1/4) targetEstimate)) d.1
  have hρRange : ρ∈Ioc (0:ℝ) 1 := by
    have h := computedDiscreteTarget_range lo (1/4) targetEstimate (reservoirCoordinates.symm d.1.1) d.1.2
    exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1,h.2.trans (by norm_num)⟩
  have hDur := discreteFamily_reportedDuration_upper P νP hlh policyEstimate hC q ρ hρRange d.2 hTags
  change π.expectedDuration P≤ρ+g+(if c=0 then 1 else 0) at hDur
  have hTarget := coordinateDiscreteTarget_error_dominates P hP hlo hlh hzstar hMin hJ hSize targetEstimate d.1
  change ρ-P.intervalScalarRatio lo (1/4)≤ξ at hTarget
  have hZRange : Z∈Icc lo (1/4:ℝ) := discreteOfflineCoefficient_range hlh targetEstimate policyEstimate a
  have hIndex : (discreteOfflinePrepare lo (1/4) targetEstimate policyEstimate a).2=validationPolicyIndex c := rfl
  have hEndpoint : Z*(if c=0 then 1 else 0)≤(μ/2)*normalizedScalarGap P (1/(1+Z)) := by
    by_cases hc : c=0
    · have hZ : Z=lo := by
        dsimp only [Z,discreteOfflineCoefficient]
        rw [hIndex,hc,validationPolicyIndex_zero]
        exact familyCoefficient_zero lo (1/4) J
      rw [if_pos hc,mul_one,hZ]
      exact hBoundary
    · rw [if_neg hc,mul_zero]
      have hWeight : 1/(1+Z)∈Icc (0:ℝ) 1 := by
        have hz0 : 0<Z := hlo.trans_le hZRange.1
        exact ⟨div_nonneg zero_le_one (by linarith only [hz0]),(div_le_one (by linarith only [hz0] : 0<1+Z)).mpr (by linarith only [hz0])⟩
      exact mul_nonneg (by positivity) (normalizedScalarGap_nonnegative P hP hWeight)
  have hTime : π.expectedDuration P≤P.intervalScalarRatio lo (1/4)+g+ξ+0+(if c=0 then 1 else 0) := by
    linarith only [hDur,hTarget]
  have hRegret : optimalScalarValue P 1 Z-π.scalarObjective P 1 Z≤discreteOfflineRegret P νP lo (1/4) targetEstimate policyEstimate hC a := le_rfl
  have h := discreteCalibration_reward_master P π hP hlo hZRange hM hμM (δ:=0) (by norm_num)
    hRegret hTime hEndpoint
  simpa only [normalizedCoefficient,mul_zero,sub_zero] using h

end ProphetSecretary.Statistics.Calibration
