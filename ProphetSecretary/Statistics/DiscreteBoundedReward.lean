import ProphetSecretary.Statistics.DiscreteRewardSurplus
import ProphetSecretary.Statistics.DiscreteGapDiameter
import ProphetSecretary.Statistics.DiscreteEndpointConstants
import ProphetSecretary.Statistics.DiscreteMomentClassAbsorption
import ProphetSecretary.Model.FirstMomentLayercake

/-!
# A uniform reward guarantee for the discrete bounded learner

The first-moment cutoff and all structural constants are chosen before
the instance and its size. The finite quadratic diameter controls the
bounded first-moment class; the rank gap floor pays for the logarithmic
errors in the remaining class. Nonnegative reward covers small budgets.
-/

set_option maxHeartbeats 1400000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

/-- Reward part of `upbayes:theorem`, with the exact independent
callback confidence requirements kept explicit until planner specialization. -/
theorem exists_discrete_reward_constant (μ μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀μ : μ₀≤μ) (hμHi : μ<1/64) :
    ∃ K : ℝ,0<K ∧ ∀ (n m J : ℕ) [NeZero n] [NeZero m] (P : Instance n),
      (∀ i,∀ᵐ x ∂P.law i,x≤1) → μ≤P.expectedMaximum → P.expectedMaximum≤1/64 →
      P.positiveCount≤2*Real.log (m:ℝ) →
      let lo := discreteLowerCoefficient μ₀
      ∀ (TSeed PSeed : Type) [MeasurableSpace TSeed] [MeasurableSpace PSeed]
        (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
        (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
        (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
        (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
          policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)),
        0<J → (m:ℝ)*(1/4-lo)≤J →
        (2≤m → ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
          νT.real {s | 1/(m:ℝ)< |targetEstimate (calibratedReservoir q) (familyCoefficient lo (1/4) J j.val) s-
            optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo (1/4) J j.val)|}≤1/((m:ℝ)^2*(J+1))) →
        (2≤m → ∀ q : Reservoir n m,(∀ i l,0≤q i l) → (∀ i l,q i l≤1) →
          ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
            νP.real {s | discretePolicyAccuracy m lo < |policyEstimate (calibratedReservoir q) A u z s-
              (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J) →
        optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤
          (discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC).expectedReward P := by
  have hμ : 0<μ := hμ₀.trans_le hμ₀μ
  have hμ₀Hi : μ₀≤1/64 := hμ₀μ.trans hμHi.le
  let lo := discreteLowerCoefficient μ₀
  have hloRange := discreteLowerCoefficient_bounds hμ₀ hμ₀Hi
  have hlo : 0<lo := hloRange.1
  have hlh : lo<1/4 := hloRange.2
  obtain ⟨S₀,KG,η,hS₀,hKG,hη,hGeometry⟩ := discrete_gap_diameter_constants μ lo hμ hlo hlh
  let A := discreteRewardErrorConstant μ lo KG
  have hRpos := empiricalCandidateRegretConstant_positive hlo hlh.le
  have hA : 0≤A := by
    dsimp [A,discreteRewardErrorConstant,discreteErrorMeanConstant,targetSignedErrorMeanConstant,fixedReferenceRatioMeanConstant,
      discreteErrorSecondMomentConstant,targetSignedErrorSecondMomentConstant]
    positivity
  obtain ⟨K,hK,hBound⟩ := exists_discrete_two_class_constant μ A η S₀ hμ hA hη hS₀
  refine ⟨K,hK,?_⟩
  intro n m J hn hm P hcap hMean hM hCount
  dsimp only
  intro TSeed PSeed hTS hPS νT νP hνT hνP targetEstimate policyEstimate hT hC hJ hSize hTargetConf hPolicyConf
  have hP := P.integrable_maximum_of_bounded hcap
  obtain ⟨zref,hzref,hDist,hFloor⟩ := hGeometry n P hcap hMean
  let Mode := if P.totalFirstMoment≤S₀ then (1:ℝ) else 1+P.positiveCount
  let D := DiscreteAnalyticData n m J TSeed PSeed
  let O := discreteAnalyticDataLaw (m:=m) (J:=J) P νT νP
  let Z := fun d : D => discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate (eraseDiscreteAnalyticTags d)
  let F := fun d : D => normalizedScalarGap P (normalizedCoefficient (Z d))
  let G := ∫ d,F d ∂O
  let L := discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC
  have hS := P.totalFirstMoment_nonnegative
  have hL : 0≤P.positiveCount := P.tailCount_nonnegative 0
  have hSL := P.totalFirstMoment_le_positiveCount hcap
  have hMode : 0<Mode := by dsimp [Mode]; split_ifs <;> linarith
  have hErase := eraseDiscreteAnalyticTags_measurePreserving (m:=m) (J:=J) P νT νP
  have hRawF := integrable_discreteOfflineGap (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC hcap hlo.le hlh.le
  have hFI : Integrable F O := hErase.integrable_comp_of_integrable hRawF
  have hz (d : D) : Z d∈Icc lo (1/4:ℝ) := discreteOfflineCoefficient_range hlh.le targetEstimate policyEstimate _
  have hF0 (d : D) : 0≤F d := normalizedScalarGap_nonnegative P hP
    (show normalizedCoefficient (Z d)∈Icc (0:ℝ) 1 from
      ⟨(by norm_num : (0:ℝ)≤4/5).trans (normalizedCoefficient_mem ⟨hlo.le.trans (hz d).1,(hz d).2⟩).1,
        (normalizedCoefficient_mem ⟨hlo.le.trans (hz d).1,(hz d).2⟩).2⟩)
  have hG : 0≤G := integral_nonneg hF0
  have hGapFloor (hLarge : S₀<P.totalFirstMoment) : η/(1+P.positiveCount)≤G := by
    have h := integral_mono (integrable_const (η/(1+P.positiveCount))) hFI (fun d => (hFloor hLarge _ (hz d)).le)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hNonneg : 0≤L.expectedReward P := (L.randomizedPolicy P).expectedReward_nonnegative P
  have hCM : optimalCompetitiveRatio*P.expectedMaximum≤1 := by
    have h := mul_nonneg (sub_nonneg.mpr optimalCompetitiveRatio_le_one) P.expectedMaximum_nonnegative
    nlinarith only [h,hM]
  have hBoundary : lo≤(μ/2)*normalizedScalarGap P (1/(1+lo)) := by
    simpa only [lo,discreteUpperRewardWeight] using
      (discreteLowerCoefficient_endpoint_gap μ μ₀ hμ₀ hμ₀μ hμ₀Hi P hcap hMean).2
  have hSurplus (hm2 : 2≤m) : optimalCompetitiveRatio*P.expectedMaximum+(μ/4)*G-
      A*(1+P.totalFirstMoment*(1+P.totalFirstMoment)+Mode)/(m:ℝ)≤L.expectedReward P :=
    discreteLearner_reward_surplus P hcap hM hμ hMean hlo hlh.le hKG hMode hzref hBoundary hDist
      hm2 hCount hJ hSize νT νP targetEstimate policyEstimate hT hC (hTargetConf hm2) (hPolicyConf hm2)
  exact hBound m (NeZero.pos m) P.totalFirstMoment P.positiveCount G (L.expectedReward P)
    (optimalCompetitiveRatio*P.expectedMaximum) hS hL hSL hCount hG hNonneg hCM hGapFloor hSurplus

end ProphetSecretary.Statistics.Calibration
