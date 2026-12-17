import ProphetSecretary.Statistics.DiscreteAnalyticErrors
import ProphetSecretary.Statistics.DiscreteConditioning

/-!
# Reach guarantee of the actual discrete learner

The terminal numerical policy has reported mean at least fifteen
sixteenths. Categorical rank calibration therefore loses only the mesh
increment and a quadratic calibration term, including the last sentinel.
Fresh online query randomness then transfers duration to each reach event.
-/

set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} [hn : NeZero n] [NeZero m] {TSeed PSeed : Type}
  [MeasurableSpace TSeed] [MeasurableSpace PSeed]

include hn in
lemma frozenDiscreteFamily_duration_le_reach (P : Instance n) (νP : Measure PSeed) [IsProbabilityMeasure νP]
    {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (hq : ∀ i l,0≤q i l) (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      νP.real {s | discretePolicyAccuracy m lo < |estimate (calibratedReservoir q) A u z s-
        (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J)
    (j : Fin (J+1)) (i : Fin n) :
    (frozenDiscreteFamilyPolicy lo (1/4) estimate q j).meanDuration P (policyQueryArrayLaw νP)≤
      (frozenDiscreteFamilyPolicy lo (1/4) estimate q j).reachProbability P (policyQueryArrayLaw νP) i+6/(m:ℝ) :=
  discreteFamily_duration_le_reach P νP hlo hlh (familyCoefficient_range hlh J) estimate he
    (calibratedReservoir q) (calibratedReservoir_nonnegative q hq) (calibratedReservoir_design_count q) hP hConf j i

omit [MeasurableSpace TSeed] in
include hn in
lemma discreteAnalytic_reach_point (P : Instance n)
    (hPInt : Integrable Instance.maximum P.valuesLaw) (hM : P.expectedMaximum≤1/64)
    (νP : Measure PSeed) [IsProbabilityMeasure νP] {lo : ℝ}
    (hlo : 0<lo) (hlh : lo≤1/4) (hJ : 0<J) (hSize : (m:ℝ)*(1/4-lo)≤J)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (d : DiscreteAnalyticData n m J TSeed PSeed) (hTags : ∀ l,(d.2 l).2∈Icc (0:ℝ) 1)
    (hq : ∀ i l,0≤discreteOfflineEmpiricalBlock (eraseDiscreteAnalyticTags d) i l)
    (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      νP.real {s | discretePolicyAccuracy m lo < |policyEstimate (calibratedReservoir (discreteOfflineEmpiricalBlock (eraseDiscreteAnalyticTags d))) A u z s-
        (totalEmpiricalInstance (calibratedReservoir (discreteOfflineEmpiricalBlock (eraseDiscreteAnalyticTags d)))).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J)
    (i : Fin n) :
    let a := eraseDiscreteAnalyticTags d
    let π := conditionalDiscretePolicy νP lo (1/4) targetEstimate policyEstimate hC a
    let g := discreteAnalyticValidationError P νP lo (1/4) targetEstimate policyEstimate d
    coordinateDiscreteTarget lo (1/4) targetEstimate d.1+g-(1/lo+12)/(m:ℝ)-2*g^2≤
      π.rule.reachProbability P π.seedLaw i := by
  let a := eraseDiscreteAnalyticTags d
  let q := discreteOfflineEmpiricalBlock a
  let ρ := coordinateDiscreteTarget lo (1/4) targetEstimate d.1
  let π := conditionalDiscretePolicy (J:=J) νP lo (1/4) targetEstimate policyEstimate hC a
  let g := discreteAnalyticValidationError P νP lo (1/4) targetEstimate policyEstimate d
  have hρ : ρ∈Icc (1/2:ℝ) (3/4) := computedDiscreteTarget_range lo (1/4) targetEstimate (reservoirCoordinates.symm d.1.1) d.1.2
  have hDuration := (discreteFamily_reportedDuration_bounds P νP hPInt hM hlo hlh hJ hSize policyEstimate hC q hq hP hConf hρ d.2 hTags).2
  change ρ+g-(1/lo+6)/(m:ℝ)-2*g^2≤π.expectedDuration P at hDuration
  have hReach := frozenDiscreteFamily_duration_le_reach P νP hlo hlh policyEstimate hC q hq hP hConf
    (discreteOfflinePrepare lo (1/4) targetEstimate policyEstimate a).2 i
  change π.expectedDuration P≤π.rule.reachProbability P π.seedLaw i+6/(m:ℝ) at hReach
  have hCost : (1/lo+6)/(m:ℝ)+6/(m:ℝ)=(1/lo+12)/(m:ℝ) := by ring
  linarith only [hDuration,hReach,hCost]

include hn in
/-- Reach part of `upbayes:theorem`, averaged over the actual two-block
learner and its independent online execution. -/
theorem discreteLearner_reach_lower (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hM : P.expectedMaximum≤1/64)
    (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ))
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4) (hJ : 0<J) (hSize : (m:ℝ)*(1/4-lo)≤J)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hTargetConf : ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
      νT.real {s | 1/(m:ℝ)< |targetEstimate (calibratedReservoir q) (familyCoefficient lo (1/4) J j.val) s-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo (1/4) J j.val)|}≤1/((m:ℝ)^2*(J+1)))
    (hPolicyConf : ∀ q : Reservoir n m,(∀ i l,0≤q i l) → (∀ i l,q i l≤1) →
      ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
        νP.real {s | discretePolicyAccuracy m lo < |policyEstimate (calibratedReservoir q) A u z s-
          (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J)
    (i : Fin n) :
    optimalCompetitiveRatio-(1/lo+18)/(m:ℝ)≤
      (discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC).reachProbability P i := by
  let D := DiscreteAnalyticData n m J TSeed PSeed
  let A := discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP
  let O := discreteOfflineDataLaw (m:=m) (J:=J) P νT νP
  let ρ := fun d : D => coordinateDiscreteTarget lo (1/4) targetEstimate d.1
  let g := discreteAnalyticValidationError (J:=J) P νP lo (1/4) targetEstimate policyEstimate
  let q := fun d : D => (conditionalDiscretePolicy νP lo (1/4) targetEstimate policyEstimate hC (eraseDiscreteAnalyticTags d)).rule.reachProbability P (policyQueryArrayLaw νP) i
  have hP := P.integrable_maximum_of_bounded hcap
  have hErase := eraseDiscreteAnalyticTags_measurePreserving (m:=m) (J:=J) P νT νP
  have hRawQ := integrable_conditionalDiscreteReach (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC i
  have hqI : Integrable q A := hErase.integrable_comp_of_integrable hRawQ
  have hρM := measurable_coordinateDiscreteTarget (J:=J) lo (1/4) targetEstimate hT
  have hρI : Integrable ρ A := by
    apply Integrable.of_bound (hρM.comp measurable_fst).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun d => by
      have hr := computedDiscreteTarget_range lo (1/4) targetEstimate (reservoirCoordinates.symm d.1.1) d.1.2
      change ρ d∈Icc (1/2:ℝ) (3/4) at hr
      simp only [Function.comp_apply]
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [hr.1] : 0≤ρ d)]
      exact hr.2.trans (by norm_num)
  have hGI : Integrable g A := by simpa only [pow_one] using
    integrable_discreteAnalyticValidationError_pow (J:=J) (lo:=lo) (hi:=1/4) P νT νP targetEstimate policyEstimate hT hC 1
  have hG2I := integrable_discreteAnalyticValidationError_pow (J:=J) (lo:=lo) (hi:=1/4) P νT νP targetEstimate policyEstimate hT hC 2
  have hFirst : MeasurePreserving (fun d : D => d.1.1) A (P.trainingCoordinateLaw m) := measurePreserving_fst.comp measurePreserving_fst
  have hData : ∀ᵐ a ∂P.trainingCoordinateLaw m,∀ j l,0≤a (j,l) ∧ a (j,l)≤1 := by
    simp only [ae_all_iff]
    intro j l
    exact (measurePreserving_eval (fun v : Fin n × Fin m => P.law v.1) (j,l)).quasiMeasurePreserving.ae ((P.nonnegative j).and (hcap j))
  have hCountCut : P.positiveCount≤calibratedCountCutoff m := by
    have hLog : 0≤Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤m by omega))
    have hCut := calibratedCountCutoff_ge_four_log (show 1≤m by omega)
    linarith
  have hPoint : ∀ᵐ d ∂A,ρ d+g d-(1/lo+12)/(m:ℝ)-2*g d^2≤q d := by
    filter_upwards [hFirst.quasiMeasurePreserving.ae hData,discreteAnalyticTags_mem_unit P νT νP] with d hd hTags
    exact discreteAnalytic_reach_point P hP hM νP hlo hlh hJ hSize targetEstimate policyEstimate hC d hTags
      (fun j l => (hd j l).1) hCountCut (hPolicyConf _ (fun j l => (hd j l).1) (fun j l => (hd j l).2)) i
  have h := integral_mono_ae (((hρI.add hGI).sub (integrable_const ((1/lo+12)/(m:ℝ)))).sub (hG2I.const_mul 2)) hqI hPoint
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (f:=fun d => ρ d+g d-(1/lo+12)/(m:ℝ)) (g:=fun d => 2*g d^2)
      ((hρI.add hGI).sub (integrable_const _)) (hG2I.const_mul 2),
    integral_sub (f:=fun d => ρ d+g d) (g:=fun _ => (1/lo+12)/(m:ℝ))
      (hρI.add hGI) (integrable_const _),integral_add hρI hGI,
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  have hG := discreteAnalyticValidationError_moments (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC
  have hρLower := coordinateDiscreteTarget_mean_lower (J:=J) P νT hlo hlh hJ hSize targetEstimate hT hTargetConf
  have hInfo : MeasurePreserving (Prod.fst : D → DiscreteFirstInformation n m J TSeed) A (discreteFirstInformationLaw P νT) := measurePreserving_fst
  have hρMap := hInfo.hasLaw.integral_comp hρM.aestronglyMeasurable
  change (∫ d : D,ρ d ∂A)=_ at hρMap
  have hρLower' : optimalCompetitiveRatio-1/(m:ℝ)^2≤∫ d,ρ d ∂A := by rw [hρMap]; exact hρLower
  have hQMap := hErase.hasLaw.integral_comp hRawQ.aestronglyMeasurable
  have hActual := discreteLearnerCore_reachProbability_eq_integral (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC i
  have hQEq : (∫ d,q d ∂A)=(discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC).reachProbability P i := hQMap.trans hActual.symm
  rw [hQEq] at h
  have hGMean := (abs_le.mp hG.1).1
  have hmR : (0:ℝ)<m := by exact_mod_cast (NeZero.pos m)
  have hm1 : (1:ℝ)≤m := by exact_mod_cast (NeZero.pos m)
  have hInv2 : 1/(m:ℝ)^2≤1/(m:ℝ) := one_div_le_one_div_of_le hmR (by nlinarith only [hm1])
  have hInv1 : 1/((m:ℝ)+1)≤1/(m:ℝ) := one_div_le_one_div_of_le hmR (by linarith)
  have hCost : 1/(m:ℝ)^2+1/((m:ℝ)+1)+(1/lo+12)/(m:ℝ)+2*(2/(m:ℝ))≤(1/lo+18)/(m:ℝ) := by
    have hSum := add_le_add (add_le_add (add_le_add hInv2 hInv1) (le_refl ((1/lo+12)/(m:ℝ)))) (le_refl (2*(2/(m:ℝ))))
    exact hSum.trans_eq (by ring)
  linarith only [h,hρLower',hGMean,hG.2,hCost]

end ProphetSecretary.Statistics.Calibration
