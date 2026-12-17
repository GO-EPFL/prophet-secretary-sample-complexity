import ProphetSecretary.Statistics.DiscreteGridPreparationLaw
import ProphetSecretary.Statistics.DiscreteRankConditioning
import ProphetSecretary.Statistics.DiscreteReportedAnalysis

/-!
# Reward and reach under the actual finite-grid input law

Reported validation records and timestamp collisions are accounted for
separately. Fresh online rank execution has exactly the comparison-policy law.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]

section Transfer
variable (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
  [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
  {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi) (hhi : hi≤1/4) (N : ℕ) (hN : 0<N)
  (T : DiscreteTargetEstimator n m TSeed) (E : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => T p.1 p.2.1 p.2.2))
  (hE : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    E p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))

local notation "f" => uniformGridRound N hN
local notation "C" => discreteClockEstimate f E
local notation "hC" => measurable_discreteClockEstimate (measurable_uniformGridRound N hN) E hE
local notation "A" => discreteReportedPrepare (J:=J) (terminalClockReport f) lo hi T C
local notation "O" => discreteOfflineDataLaw (m:=m) (J:=J) P νT νP
local notation "R" => discreteRankLearnerCore (J:=J) lo hi (discreteRankInputLaw νT νP N hN) T E hT hE
local notation "L" => discreteLearnerCore (J:=J) lo hi νT νP T C hT hC

private lemma gridClock_range (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : f t∈Icc (0:ℝ) t :=
  ⟨(uniformGridRound_bounds N hN ht).1,(uniformGridRound_bounds N hN ht).2.1⟩

private lemma reportedClock_error (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    terminalClockReport f t≤t ∧ t-terminalClockReport f t≤1/(N:ℝ) := by
  have h := terminalClockReport_range ht (by positivity : (0:ℝ)≤1/(N:ℝ))
    (fun _ hu => uniformGridRound_bounds N hN hu)
  exact ⟨h.1.2,h.2⟩

include hlo hlh hhi in
/-- Explicit transfer before absorbing clock losses into the statistical constant. -/
theorem discreteGridLearner_reward_transfer (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) :
    (L).expectedReward P-(m:ℝ)*(((J+1:ℕ):ℝ)*(1/(N:ℝ)))-
      (m:ℝ)*(((n:ℝ)*((n:ℝ)-1))/(2*(N:ℝ)))≤(R).expectedReward P := by
  have hP := P.integrable_maximum_of_bounded hcap
  let F := fun a : DiscretePreparation n m J => (preparedDiscreteRandomizedPolicy νP lo hi C hC a).expectedReward P
  have hF := measurable_preparedDiscreteReward (J:=J) P νP lo hi C hC
  have hRange (a : DiscretePreparation n m J) : F a∈Icc (0:ℝ) 1 :=
    ⟨(preparedDiscreteRandomizedPolicy νP lo hi C hC a).expectedReward_nonnegative P,
      ((preparedDiscreteRandomizedPolicy νP lo hi C hC a).expectedReward_le_maximum P hP).trans
        (P.expectedMaximum_le_of_bounded zero_le_one hcap)⟩
  have hReport := discreteReported_reward_loss (J:=J) P νT νP (terminalClockReport f)
    (measurable_terminalClockReport (measurable_uniformGridRound N hN)) lo hi T C hT hC
    (1/(N:ℝ)) (reportedClock_error N hN) hcap
  have hGrid := discreteGrid_preparation_observable_loss P νT νP hlo hlh hhi N hN T E hT hE F hF hRange
  let νV := (validationGridPairLaw n N hN).prod
    ((policyQueryArrayLaw (n:=n) (J:=J) νP).prod (upwardUniformGridLaw N hN))
  let times := roundedSortedTimesLaw n N hN
  have hFresh (a : DiscretePreparation n m J) :
      (roundedPreparedDiscreteRankPolicy νP times lo hi E hE a).expectedReward P=F a :=
    roundedPreparedDiscreteRankPolicy_expectedReward_eq P νP (measurable_uniformGridRound N hN)
      hlo hlh hhi (gridClock_range N hN) E hE a hP
  have hEq : (R).expectedReward P=∫ p,F (prepareRankDiscreteCalibration lo hi T E p)
      ∂(P.reservoirLaw (2*m)).prod (discreteRankInputLaw νT νP N hN) := by
    have h := discreteRankLearnerCore_reward_eq_training_integral (m:=m) (J:=J) P νT νP νV times lo hi T E hT hE hP
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun p => hFresh _)))
  rw [hEq]
  linarith only [hReport,hGrid]

include hlo hlh hhi in
theorem discreteGridLearner_reach_transfer (i : Fin n) :
    (L).reachProbability P i-(m:ℝ)*(((J+1:ℕ):ℝ)*(1/(N:ℝ)))-
      (m:ℝ)*(((n:ℝ)*((n:ℝ)-1))/(2*(N:ℝ)))≤(R).reachProbability P i := by
  let F := fun a : DiscretePreparation n m J => (preparedDiscretePolicy lo hi C a).reachProbability P (policyQueryArrayLaw νP) i
  have hF := measurable_preparedDiscreteReach (J:=J) P νP lo hi C hC i
  have hRange (a : DiscretePreparation n m J) : F a∈Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hReport := discreteReported_reach_loss (J:=J) P νT νP (terminalClockReport f)
    (measurable_terminalClockReport (measurable_uniformGridRound N hN)) lo hi T C hT hC
    (1/(N:ℝ)) (reportedClock_error N hN) i
  have hGrid := discreteGrid_preparation_observable_loss P νT νP hlo hlh hhi N hN T E hT hE F hF hRange
  let νV := (validationGridPairLaw n N hN).prod
    ((policyQueryArrayLaw (n:=n) (J:=J) νP).prod (upwardUniformGridLaw N hN))
  let times := roundedSortedTimesLaw n N hN
  have hFresh (a : DiscretePreparation n m J) :
      (roundedPreparedDiscreteRankPolicy νP times lo hi E hE a).reachProbability P i=F a :=
    roundedPreparedDiscreteRankPolicy_reachProbability_eq P νP (measurable_uniformGridRound N hN)
      hlo hlh hhi (gridClock_range N hN) E hE a i
  have hEq : (R).reachProbability P i=∫ p,F (prepareRankDiscreteCalibration lo hi T E p)
      ∂(P.reservoirLaw (2*m)).prod (discreteRankInputLaw νT νP N hN) := by
    have h := discreteRankLearnerCore_reach_eq_training_integral (m:=m) (J:=J) P νT νP νV times lo hi T E hT hE i
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun p => hFresh _)))
  rw [hEq]
  linarith only [hReport,hGrid]

end Transfer
end ProphetSecretary.Statistics.Calibration
