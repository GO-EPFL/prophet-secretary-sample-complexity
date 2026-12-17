import ProphetSecretary.Statistics.DiscreteBoundedReward
import ProphetSecretary.Statistics.DiscreteReachGuarantee

/-!
# Reward and reach for the implemented two-block discrete learner

The same constant controls reward and every reach probability. Its
only algorithmic inputs are the explicit fresh-call confidence bounds;
concrete independent-key scalar callbacks discharge them separately.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

/-- The full statistical bounded guarantee for arbitrary valid scalar
callbacks, uniformly before the instance, finite size and sample budget. -/
theorem exists_discrete_bounded_constant (μ μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀μ : μ₀≤μ) (hμHi : μ<1/64) :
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
        let L := discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC
        optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤L.expectedReward P ∧
          ∀ i : Fin n,optimalCompetitiveRatio-K/(m:ℝ)≤L.reachProbability P i := by
  obtain ⟨KR,hKR,hReward⟩ := exists_discrete_reward_constant μ μ₀ hμ₀ hμ₀μ hμHi
  let lo := discreteLowerCoefficient μ₀
  have hlo := (discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)).1
  have hlh := (discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)).2.le
  let K := max KR (max (1/lo+18) 1)
  have hK : 0<K := hKR.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro n m J hn hm P hcap hMean hM hCount
  dsimp only
  intro TSeed PSeed hTS hPS νT νP hνT hνP targetEstimate policyEstimate hT hC hJ hSize hTargetConf hPolicyConf
  let L := discreteLearnerCore (J:=J) lo (1/4) νT νP targetEstimate policyEstimate hT hC
  have hmR : (0:ℝ)<m := by exact_mod_cast (NeZero.pos m)
  refine ⟨?_,?_⟩
  · have h := hReward n m J P hcap hMean hM hCount TSeed PSeed νT νP targetEstimate policyEstimate hT hC hJ hSize hTargetConf hPolicyConf
    exact (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) hmR.le) _).trans h
  · intro i
    by_cases hm2 : 2≤m
    · have h := discreteLearner_reach_lower P hcap hM hm2 hCount νT νP hlo hlh hJ hSize
        targetEstimate policyEstimate hT hC (hTargetConf hm2) (hPolicyConf hm2) i
      have hKC : 1/lo+18≤K := (le_max_left _ _).trans (le_max_right _ _)
      exact (sub_le_sub_left (div_le_div_of_nonneg_right hKC hmR.le) _).trans h
    · have hm1 : m=1 := by have hp := NeZero.pos m; omega
      have hKC : 1≤K := (le_max_right _ _).trans (le_max_right _ _)
      have hNonnegative : 0≤L.reachProbability P i := measureReal_nonneg
      have hKdiv : K/(m:ℝ)=K := by rw [hm1]; norm_num
      rw [hKdiv]
      linarith only [hKC,hNonnegative,optimalCompetitiveRatio_le_one]

end ProphetSecretary.Statistics.Calibration
