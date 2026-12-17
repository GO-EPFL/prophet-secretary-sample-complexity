import ProphetSecretary.Statistics.DiscreteAnalyticErrors
import ProphetSecretary.Statistics.DiscreteMasterPointwise
import ProphetSecretary.Statistics.DiscreteNumericalRegret
import ProphetSecretary.Statistics.DiscreteRewardExpectation

/-!
# Expected reward surplus of the actual discrete learner

The auxiliary tags are erased before execution. The signed target error
is fixed at a ratio minimizer, while coefficient absorption uses the
separate fixed gap-minimizing reference. All expectations below are over
the proved product laws of the implemented two-block experiment.
-/

set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

noncomputable def discreteRewardErrorConstant (μ lo K : ℝ) : ℝ :=
  empiricalCandidateRegretConstant lo (1/4)+5+discreteErrorMeanConstant lo (1/4)/4+
    K*discreteErrorSecondMomentConstant lo/μ

lemma twoClassCost_bound {a b s t : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : 0≤s) (ht : 0≤t) :
    a*s+b*t≤(a+b)*(s+t) := by nlinarith [mul_nonneg ha ht,mul_nonneg hb hs]

variable {n m J : ℕ} [hn : NeZero n] [NeZero m] {TSeed PSeed : Type}
  [MeasurableSpace TSeed] [MeasurableSpace PSeed]

include hn in
/-- The statistical surplus bound before the bounded/large first-moment
split. The coefficient-control hypothesis is supplied by the proved
finite scalar diameter and rank first-moment theorems. -/
theorem discreteLearner_reward_surplus (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hM : P.expectedMaximum≤1/64)
    {μ lo K Mode zref : ℝ} (hμ : 0<μ) (hμM : μ≤P.expectedMaximum)
    (hlo : 0<lo) (hlh : lo≤1/4) (hK : 0<K) (hMode : 0<Mode) (hzref : zref∈Icc lo (1/4:ℝ))
    (hBoundary : lo≤(μ/2)*normalizedScalarGap P (1/(1+lo)))
    (hGeometry : ∀ z∈Icc lo (1/4:ℝ),(z-zref)^2≤K*Mode*normalizedScalarGap P (normalizedCoefficient z))
    (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ)) (hJ : 0<J) (hSize : (m:ℝ)*(1/4-lo)≤J)
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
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
          (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J) :
    optimalCompetitiveRatio*P.expectedMaximum+
      (μ/4)*(∫ d : DiscreteAnalyticData n m J TSeed PSeed,
        normalizedScalarGap P (normalizedCoefficient (discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate (eraseDiscreteAnalyticTags d)))
        ∂discreteAnalyticDataLaw P νT νP)-
      discreteRewardErrorConstant μ lo K*(1+P.totalFirstMoment*(1+P.totalFirstMoment)+Mode)/(m:ℝ)≤
      (discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC).expectedReward P := by
  let D := DiscreteAnalyticData n m J TSeed PSeed
  let A := discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP
  let O := discreteOfflineDataLaw (m:=m) (J:=J) P νT νP
  let Z := fun d : D => discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate (eraseDiscreteAnalyticTags d)
  let F := fun d : D => normalizedScalarGap P (normalizedCoefficient (Z d))
  let r := fun d : D => discreteOfflineRegret P νP lo (1/4) targetEstimate policyEstimate hC (eraseDiscreteAnalyticTags d)
  let R := fun d : D => (conditionalDiscretePolicy νP lo (1/4) targetEstimate policyEstimate hC (eraseDiscreteAnalyticTags d)).expectedReward P
  let S := 1+P.totalFirstMoment*(1+P.totalFirstMoment)
  let KR := empiricalCandidateRegretConstant lo (1/4)+5
  let KE := discreteErrorMeanConstant lo (1/4)
  let KQ := discreteErrorSecondMomentConstant lo
  have hP := P.integrable_maximum_of_bounded hcap
  obtain ⟨zstar,hzstar,hMin,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hlh
  let e := discreteAnalyticCombinedError (J:=J) P νP lo (1/4) zstar targetEstimate policyEstimate
  have hErase := eraseDiscreteAnalyticTags_measurePreserving (m:=m) (J:=J) P νT νP
  have hRawReward := integrable_conditionalDiscreteReward (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC hP
  have hRI : Integrable R A := hErase.integrable_comp_of_integrable hRawReward
  have hRawRegret := integrable_discreteOfflineRegret (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC hP hlo.le hlh
  have hrI : Integrable r A := hErase.integrable_comp_of_integrable hRawRegret
  have hRawGap := integrable_discreteOfflineGap (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC hcap hlo.le hlh
  have hFI : Integrable F A := hErase.integrable_comp_of_integrable hRawGap
  have heI : Integrable e A := by
    simpa only [pow_one] using integrable_discreteAnalyticCombinedError_pow (J:=J) P νT νP hlo hlh hzstar targetEstimate policyEstimate hT hC hP 1
  have he2I := integrable_discreteAnalyticCombinedError_pow (J:=J) P νT νP hlo hlh hzstar targetEstimate policyEstimate hT hC hP 2
  have hZM : Measurable Z := (measurable_discreteOfflineCoefficient (J:=J) lo (1/4) targetEstimate policyEstimate hT hC).comp hErase.measurable
  have hz (d : D) : Z d∈Icc lo (1/4:ℝ) := discreteOfflineCoefficient_range hlh targetEstimate policyEstimate _
  have hZeI : Integrable (fun d => Z d*e d) A := heI.bdd_mul hZM.aestronglyMeasurable (Filter.Eventually.of_forall (fun d => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hlo.le.trans (hz d).1)]
    exact (hz d).2))
  have hRegret := discreteOfflineNumerical_expected_regret_le (J:=J) P hcap hM hm hCount νT νP hlo hlh targetEstimate policyEstimate hT hC hPolicyConf
  have hRegretMap := hErase.hasLaw.integral_comp hRawRegret.aestronglyMeasurable
  have hRegret' : (∫ d,r d ∂A)≤KR*S/(m:ℝ) := hRegretMap.trans_le hRegret
  have hError := discreteAnalyticCombinedError_moments (J:=J) P νT νP hlo hlh hzstar targetEstimate policyEstimate hT hC hcap hm hCount hTargetConf
  have hRpos := empiricalCandidateRegretConstant_positive hlo hlh
  have hKE : 0≤KE := by
    dsimp [KE,discreteErrorMeanConstant,targetSignedErrorMeanConstant,fixedReferenceRatioMeanConstant]
    positivity
  have hKQ : 0≤KQ := by dsimp [KQ,discreteErrorSecondMomentConstant,targetSignedErrorSecondMomentConstant]; positivity
  have hS0 := P.totalFirstMoment_nonnegative
  have hS : 0≤S := by dsimp [S]; positivity
  have hMaster : ∀ᵐ d ∂A,(μ/2)*F d-r d-Z d*e d≤R d-optimalCompetitiveRatio*P.expectedMaximum := by
    filter_upwards [discreteAnalyticTags_mem_unit P νT νP] with d hd
    exact discreteAnalytic_reward_master_point P hP (hM.trans (by norm_num)) hμ hlo hlh hμM hzstar hMin hBoundary hJ hSize νP targetEstimate policyEstimate hC d hd
  have hDist : ∀ᵐ d ∂A,(Z d-zref)^2≤(K*Mode)*F d := Filter.Eventually.of_forall (fun d => hGeometry _ (hz d))
  have hSurplus := discrete_expected_reward_from_moments A hμ (mul_pos hK hMode)
    (by exact_mod_cast (NeZero.pos m) : (0:ℝ)<m) (hlo.le.trans hzref.1) hzref.2
    (mul_nonneg hKE hS) hFI hrI heI he2I hZeI hRI hDist hRegret' hError.1 hError.2 hMaster
  have hRewardMap := hErase.hasLaw.integral_comp hRawReward.aestronglyMeasurable
  have hActual := discreteLearnerCore_expectedReward_eq_integral (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC hP
  have hRewardEq : (∫ d,R d ∂A)=(discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC).expectedReward P := hRewardMap.trans hActual.symm
  rw [hRewardEq] at hSurplus
  apply le_trans _ hSurplus
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  have ha : 0≤KR+KE/4 := by dsimp [KR]; positivity
  have hb : 0≤K*KQ/μ := by positivity
  have hCost := twoClassCost_bound ha hb hS hMode.le
  calc
    _ = (KR+KE/4)*S+(K*KQ/μ)*Mode := by ring
    _ ≤ ((KR+KE/4)+(K*KQ/μ))*(S+Mode) := hCost
    _ = _ := rfl

end ProphetSecretary.Statistics.Calibration
