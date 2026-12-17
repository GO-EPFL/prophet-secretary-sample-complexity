import ProphetSecretary.Statistics.DiscreteAnalyticExperiment

/-!
# Signed error moments on the analytical offline experiment

The calibration error uses the independent validation block; the target
error uses only first-block information and fresh target queries. No
independence between these two errors is needed for their combined
second-moment bound.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} [NeZero m] {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed]

noncomputable def discreteAnalyticTargetError (P : Instance n) (lo hi zstar : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (d : DiscreteAnalyticData n m J TSeed PSeed) : ℝ :=
  targetSignedError P lo zstar (targetErrorBadEvent m (coordinateTargetQueryFailure (J:=J) lo hi targetEstimate)) d.1

noncomputable def discreteAnalyticCombinedError (P : Instance n) (νP : Measure PSeed) (lo hi zstar : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (d : DiscreteAnalyticData n m J TSeed PSeed) : ℝ :=
  discreteAnalyticValidationError P νP lo hi targetEstimate policyEstimate d+discreteAnalyticTargetError P lo hi zstar targetEstimate d

noncomputable def discreteErrorMeanConstant (lo hi : ℝ) : ℝ :=1+targetSignedErrorMeanConstant lo hi
noncomputable def discreteErrorSecondMomentConstant (lo : ℝ) : ℝ :=4+2*targetSignedErrorSecondMomentConstant lo

section Errors
variable (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
  [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
  {lo hi zstar : ℝ} (hlo : 0<lo) (hlh : lo≤hi) (hzstar : zstar∈Icc lo hi)
  (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
  (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
local notation "D" => DiscreteAnalyticData n m J TSeed PSeed
local notation "A" => discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP
local notation "G" => discreteAnalyticValidationError (J:=J) P νP lo hi targetEstimate policyEstimate
local notation "X" => discreteAnalyticTargetError (J:=J) (PSeed:=PSeed) P lo hi zstar targetEstimate
local notation "e" => discreteAnalyticCombinedError (J:=J) P νP lo hi zstar targetEstimate policyEstimate

include hT hC in
lemma integrable_discreteAnalyticValidationError_pow (r : ℕ) : Integrable (fun d => G d^r) A :=
  integrable_pow_of_bound (measurable_discreteAnalyticValidationError P νP lo hi targetEstimate policyEstimate hT hC)
    zero_le_one (discreteAnalyticValidationError_bound_ae P νT νP lo hi targetEstimate policyEstimate hC) r

include hlo hlh hzstar hT in
lemma measurable_discreteAnalyticTargetError : Measurable X := by
  have hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val := fun j => hlo.le.trans (familyCoefficient_range hlh J j.val).1
  have hE := measurableSet_targetErrorBadEvent (measurableSet_coordinateTargetQueryFailure lo hi targetEstimate hT hz)
  exact (measurable_targetSignedError P (hlo.le.trans hzstar.1) hE).comp measurable_fst

include hlo hlh hzstar hT in
lemma integrable_discreteAnalyticTargetError_pow (hP : Integrable Instance.maximum P.valuesLaw) (r : ℕ) :
    Integrable (fun d => X d^r) A := by
  have hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val := fun j => hlo.le.trans (familyCoefficient_range hlh J j.val).1
  have hE := measurableSet_targetErrorBadEvent (measurableSet_coordinateTargetQueryFailure lo hi targetEstimate hT hz)
  have hp : MeasurePreserving (Prod.fst : D → DiscreteFirstInformation n m J TSeed) A (discreteFirstInformationLaw P νT) := measurePreserving_fst
  exact hp.integrable_comp_of_integrable (integrable_targetSignedError_pow P hP hlo hzstar.1
    (Measure.pi (fun _ : Fin (J+1) => νT)) hE r)

include hlo hlh hzstar hT hC in
lemma integrable_discreteAnalyticCombinedError_pow (hP : Integrable Instance.maximum P.valuesLaw) (r : ℕ) :
    Integrable (fun d => e d^r) A := by
  have hM : Measurable e := (measurable_discreteAnalyticValidationError P νP lo hi targetEstimate policyEstimate hT hC).add
    (measurable_discreteAnalyticTargetError P hlo hlh hzstar targetEstimate hT)
  apply integrable_pow_of_bound hM (by positivity : 0≤3+3/((m:ℝ)*lo)) _ r
  filter_upwards [discreteAnalyticValidationError_bound_ae P νT νP lo hi targetEstimate policyEstimate hC] with d hd
  have hX := targetSignedError_abs_le P hP hlo hzstar.1
    (targetErrorBadEvent m (coordinateTargetQueryFailure (J:=J) lo hi targetEstimate)) d.1
  exact (abs_add_le (G d) (X d)).trans ((add_le_add hd hX).trans_eq (by ring))

include hlo hlh hzstar hT in
lemma discreteAnalyticTargetError_moments (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ))
    (hConf : ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
      νT.real {s | 1/(m:ℝ)< |targetEstimate (calibratedReservoir q) (familyCoefficient lo hi J j.val) s-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo hi J j.val)|}≤1/((m:ℝ)^2*(J+1))) :
    (∫ d,X d ∂A)≤targetSignedErrorMeanConstant lo hi*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) ∧
    (∫ d,X d^2 ∂A)≤targetSignedErrorSecondMomentConstant lo/(m:ℝ) := by
  have hp : MeasurePreserving (Prod.fst : D → DiscreteFirstInformation n m J TSeed) A (discreteFirstInformationLaw P νT) := measurePreserving_fst
  have hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val := fun j => hlo.le.trans (familyCoefficient_range hlh J j.val).1
  have hE := measurableSet_targetErrorBadEvent (measurableSet_coordinateTargetQueryFailure lo hi targetEstimate hT hz)
  have hf := measurable_targetSignedError (m:=m) (lo:=lo) P (hlo.le.trans hzstar.1) hE
  have hMap := hp.hasLaw.integral_comp hf.aestronglyMeasurable
  have hMap2 := hp.hasLaw.integral_comp (hf.pow_const 2).aestronglyMeasurable
  have hMom := coordinateDiscreteTarget_error_moments (J:=J) P hcap hm hCount νT hlo hlh hzstar targetEstimate hT hConf
  dsimp only at hMom
  change (∫ d : D,X d ∂A)=_ at hMap
  change (∫ d : D,X d^2 ∂A)=_ at hMap2
  rw [hMap,hMap2]
  exact hMom

include hlo hlh hzstar hT hC in
/-- The combined signed error has the required inverse-linear mean
and mean-square bounds on the actual analytical extension. -/
theorem discreteAnalyticCombinedError_moments (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ))
    (hConf : ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
      νT.real {s | 1/(m:ℝ)< |targetEstimate (calibratedReservoir q) (familyCoefficient lo hi J j.val) s-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo hi J j.val)|}≤1/((m:ℝ)^2*(J+1))) :
    (∫ d,e d ∂A)≤discreteErrorMeanConstant lo hi*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) ∧
    (∫ d,e d^2 ∂A)≤discreteErrorSecondMomentConstant lo/(m:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hG := discreteAnalyticValidationError_moments (J:=J) P νT νP lo hi targetEstimate policyEstimate hT hC
  have hX := discreteAnalyticTargetError_moments (J:=J) P νT νP hlo hlh hzstar targetEstimate hT hcap hm hCount hConf
  have hGI : Integrable G A := by simpa only [pow_one] using integrable_discreteAnalyticValidationError_pow (J:=J) (lo:=lo) (hi:=hi) P νT νP targetEstimate policyEstimate hT hC 1
  have hXI : Integrable X A := by simpa only [pow_one] using integrable_discreteAnalyticTargetError_pow (J:=J) P νT νP hlo hlh hzstar targetEstimate hT hP 1
  have hG2I := integrable_discreteAnalyticValidationError_pow (J:=J) (lo:=lo) (hi:=hi) P νT νP targetEstimate policyEstimate hT hC 2
  have hX2I := integrable_discreteAnalyticTargetError_pow (J:=J) P νT νP hlo hlh hzstar targetEstimate hT hP 2
  constructor
  · change (∫ d,G d+X d ∂A)≤_
    rw [integral_add hGI hXI]
    have hGMean : (∫ d,G d ∂A)≤1/(m:ℝ) := ((le_abs_self _).trans hG.1).trans
      (one_div_le_one_div_of_le (by exact_mod_cast (NeZero.pos m) : (0:ℝ)<m) (by linarith))
    have hFactor : 1≤1+P.totalFirstMoment*(1+P.totalFirstMoment) := by
      have hS := P.totalFirstMoment_nonnegative
      nlinarith [mul_nonneg hS (by linarith : 0≤1+P.totalFirstMoment)]
    have hOne := div_le_div_of_nonneg_right hFactor (Nat.cast_nonneg m)
    have hBound := add_le_add (hGMean.trans hOne) hX.1
    exact hBound.trans_eq (by unfold discreteErrorMeanConstant; ring)
  · have hI := integrable_discreteAnalyticCombinedError_pow (J:=J) P νT νP hlo hlh hzstar targetEstimate policyEstimate hT hC hP 2
    have h := integral_mono hI ((hG2I.add hX2I).const_mul 2) (fun d => by
      change (G d+X d)^2≤2*(G d^2+X d^2)
      nlinarith only [sq_nonneg (G d-X d)])
    rw [integral_const_mul] at h
    simp only [Pi.add_apply] at h
    rw [integral_add hG2I hX2I] at h
    apply h.trans
    exact (mul_le_mul_of_nonneg_left (add_le_add hG.2 hX.2) (by norm_num : (0:ℝ)≤2)).trans_eq
      (by unfold discreteErrorSecondMomentConstant; ring)

end Errors
end ProphetSecretary.Statistics.Calibration
