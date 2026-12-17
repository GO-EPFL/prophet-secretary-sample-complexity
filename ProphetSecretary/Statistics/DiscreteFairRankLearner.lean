import ProphetSecretary.Statistics.DiscreteFairLearner
import ProphetSecretary.Statistics.DiscreteGridGuarantee
import ProphetSecretary.Statistics.DiscreteClockScales

/-! # A finite-bit bounded learner with the sharp statistical rate -/

set_option maxHeartbeats 1400000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

noncomputable def fairDiscreteRankLearnerCore (n m J : ℕ) [NeZero n] [NeZero m]
    (lo : ℝ) (hlo : 0<lo) (hlh : lo≤1/4) (hJ : 0<J) (hm : 2≤m) : RankLearner n (2*m) :=
  let hT := inverseSampleAccuracy_mem m hm
  let hpT := discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ
  let hP := discretePolicyAccuracy_mem m (NeZero.pos m) hlo hlh
  let hpP := discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ
  let νT := discreteFairSeedLaw n m (1/(m:ℝ)) (discreteTargetFailureBudget m J) hT hpT
  let νP := discreteFairSeedLaw n m (discretePolicyAccuracy m lo) (discretePolicyFailureBound n m J) hP hpP
  discreteRankLearnerCore (J:=J) lo (1/4)
    (discreteRankInputLaw νT νP (discreteClockGrid n m lo) (discreteClockGrid_pos n m lo))
    (discreteFairTargetCall _ _ hT hpT) (publicCalibrationKeyFairCall _ _ hP hpP)
    (measurable_discreteFairTargetCall _ _ hT hpT) (measurable_publicCalibrationKeyFairCall _ _ hP hpP)

/-- Both bounds concern the actual joint finite-grid input law, including
its identity tie order and one independent comparison uniform per profile. -/
theorem fairDiscreteRankLearnerCore_bounded (μ μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀μ : μ₀≤μ) (hμHi : μ<1/64) :
    ∃ K : ℝ,0<K ∧ ∀ (n m : ℕ) [NeZero n] [NeZero m] (hm : 2≤m),
      let lo := discreteLowerCoefficient μ₀
      let J := familyGridSize m lo (1/4)
      let hz := discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)
      let L := fairDiscreteRankLearnerCore n m J lo hz.1 hz.2.le (familyGridSize_pos (NeZero.pos m) hz.2) hm
      ∀ P : Instance n,(∀ i,∀ᵐ x ∂P.law i,x≤1) → μ≤P.expectedMaximum → P.expectedMaximum≤1/64 →
        P.positiveCount≤2*Real.log (m:ℝ) →
        optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤L.expectedReward P ∧
          ∀ i : Fin n,optimalCompetitiveRatio-K/(m:ℝ)≤L.reachProbability P i := by
  obtain ⟨K,hK,hMain⟩ := fairDiscreteLearnerCore_bounded μ μ₀ hμ₀ hμ₀μ hμHi
  refine ⟨K+2,by linarith only [hK],?_⟩
  intro n m hn hmI hm
  dsimp only
  intro P hcap hMean hM hCount
  let lo := discreteLowerCoefficient μ₀
  have hz := discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)
  let J := familyGridSize m lo (1/4)
  have hJ : 0<J := familyGridSize_pos (NeZero.pos m) hz.2
  let N := discreteClockGrid n m lo
  have hN : 0<N := discreteClockGrid_pos n m lo
  let f := uniformGridRound N hN
  let hf := measurable_uniformGridRound N hN
  let hT := inverseSampleAccuracy_mem m hm
  let hpT := discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ
  let hP := discretePolicyAccuracy_mem m (NeZero.pos m) hz.1 hz.2.le
  let hpP := discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ
  let νT := discreteFairSeedLaw n m (1/(m:ℝ)) (discreteTargetFailureBudget m J) hT hpT
  let νP := discreteFairSeedLaw n m (discretePolicyAccuracy m lo) (discretePolicyFailureBound n m J) hP hpP
  let T := discreteFairTargetCall (n:=n) (m:=m) _ _ hT hpT
  let E := publicCalibrationKeyFairCall (n:=n) (m:=m) _ _ hP hpP
  let hTMeas := measurable_discreteFairTargetCall (n:=n) (m:=m) _ _ hT hpT
  let hEMeas := measurable_publicCalibrationKeyFairCall (n:=n) (m:=m) _ _ hP hpP
  have hRound : ∀ t∈Icc (0:ℝ) 1,f t∈Icc (0:ℝ) t ∧ t-f t≤1/(N:ℝ) := by
    intro t ht
    have h := uniformGridRound_bounds N hN ht
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  have hCore := hMain n m J hJ hm (Nat.le_ceil _) f hf (1/(N:ℝ)) (by positivity) hRound
    (discreteClockGrid_mesh (NeZero.pos m) hz.1) P hcap hMean hM hCount
  have hRecord := discreteClockGrid_record_error (n:=n) (NeZero.pos m)
    (familyGridSize_card_le hm hz.1.le) lo
  have hCollision := discreteClockGrid_collision_error (n:=n) (NeZero.pos m) lo
  let hCMeas := measurable_discreteClockEstimate hf E hEMeas
  have hCost : (K+2)/(m:ℝ)=K/(m:ℝ)+1/(m:ℝ)+1/(m:ℝ) := by ring
  constructor
  · have hTransfer := discreteGridLearner_reward_transfer (J:=J) P νT νP hz.1.le hz.2.le (le_refl (1/4:ℝ))
      N hN T E hTMeas hEMeas hcap
    change optimalCompetitiveRatio*P.expectedMaximum-(K+2)/(m:ℝ)≤
      (discreteRankLearnerCore (J:=J) lo (1/4) (discreteRankInputLaw νT νP N hN) T E hTMeas hEMeas).expectedReward P
    have hCoreR := hCore.1
    change optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤
      (discreteLearnerCore (J:=J) lo (1/4) νT νP T (discreteClockEstimate f E) hTMeas hCMeas).expectedReward P at hCoreR
    linarith only [hCoreR,hTransfer,hRecord,hCollision,hCost]
  · intro i
    have hTransfer := discreteGridLearner_reach_transfer (J:=J) P νT νP hz.1.le hz.2.le (le_refl (1/4:ℝ))
      N hN T E hTMeas hEMeas i
    change optimalCompetitiveRatio-(K+2)/(m:ℝ)≤
      (discreteRankLearnerCore (J:=J) lo (1/4) (discreteRankInputLaw νT νP N hN) T E hTMeas hEMeas).reachProbability P i
    have hCoreq := hCore.2 i
    change optimalCompetitiveRatio-K/(m:ℝ)≤
      (discreteLearnerCore (J:=J) lo (1/4) νT νP T (discreteClockEstimate f E) hTMeas hCMeas).reachProbability P i at hCoreq
    linarith only [hCoreq,hTransfer,hRecord,hCollision,hCost]

end ProphetSecretary.Statistics.Calibration
