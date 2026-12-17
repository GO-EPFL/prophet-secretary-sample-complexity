import ProphetSecretary.Statistics.DiscreteReportedPreparation
import ProphetSecretary.Statistics.DiscretePreparationStatistics
import ProphetSecretary.Probability.BoundedPreparationCoupling

/-! # Statistical cost of reporting rounded validation times -/

set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]

section Coupling
variable (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
  [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
  (f : ℝ → ℝ) (hf : Measurable f) (lo hi : ℝ)
  (T : DiscreteTargetEstimator n m TSeed) (C : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => T p.1 p.2.1 p.2.2))
  (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  (δ : ℝ) (hRound : ∀ t∈Icc (0:ℝ) 1,f t≤t ∧ t-f t≤δ)

local notation "O" => discreteOfflineDataLaw (m:=m) (J:=J) P νT νP
local notation "A" => discreteOfflinePrepare (J:=J) lo hi T C
local notation "B" => discreteReportedPrepare (J:=J) f lo hi T C

include hf hT hC hRound in
lemma discreteReported_observable_loss (F : DiscretePreparation n m J → ℝ)
    (hF : Measurable F) (hRange : ∀ a,F a∈Icc (0:ℝ) 1) :
    (∫ d,F (A d) ∂O)-(m:ℝ)*(((J+1:ℕ):ℝ)*δ)≤∫ d,F (B d) ∂O := by
  let E := {d : DiscreteOfflineData n m J TSeed PSeed |
    discreteReportedCategories f lo hi C d≠discreteOfflineCategories lo hi C d}
  have hCat : Measurable (discreteOfflineCategories (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) lo hi C) := by
    apply measurable_pi_lambda
    intro l
    exact measurable_orderedDurationIndex
      (fun j => measurable_discreteValidationTimes lo hi C hC
        measurable_discreteOfflineEmpiricalBlock (by fun_prop) j) (by fun_prop)
  have hE : MeasurableSet E := (measurableSet_eq_fun
    (measurable_discreteReportedCategories f hf lo hi C hC) hCat).compl
  have hLoss := integral_observable_loss_of_agree_off_event O A B
    (measurable_discreteOfflinePrepare lo hi T C hT hC)
    (measurable_discreteReportedPrepare f hf lo hi T C hT hC) F hF hRange E hE
    (fun d hd => (discreteReportedPrepare_eq_of_categories f lo hi T C d (not_ne_iff.mp hd)).symm)
  have hProb := discreteReportedCategories_mismatch_probability (J:=J) f hf lo hi C hC P νT νP δ hRound
  linarith

include hf hT hC hRound in
lemma discreteReported_reward_loss (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) :
    (discreteLearnerCore (J:=J) lo hi νT νP T C hT hC).expectedReward P-
      (m:ℝ)*(((J+1:ℕ):ℝ)*δ)≤
      ∫ d,(preparedDiscreteRandomizedPolicy νP lo hi C hC (B d)).expectedReward P ∂O := by
  have hP := P.integrable_maximum_of_bounded hcap
  have h := discreteReported_observable_loss (J:=J) P νT νP f hf lo hi T C hT hC δ hRound
    (fun a => (preparedDiscreteRandomizedPolicy νP lo hi C hC a).expectedReward P)
    (measurable_preparedDiscreteReward P νP lo hi C hC)
    (fun a => ⟨(preparedDiscreteRandomizedPolicy νP lo hi C hC a).expectedReward_nonnegative P,
      ((preparedDiscreteRandomizedPolicy νP lo hi C hC a).expectedReward_le_maximum P hP).trans
        (P.expectedMaximum_le_of_bounded zero_le_one hcap)⟩)
  rw [discreteLearnerCore_expectedReward_eq_integral (J:=J) P νT νP lo hi T C hT hC hP]
  exact h

include hf hT hC hRound in
lemma discreteReported_reach_loss (i : Fin n) :
    (discreteLearnerCore (J:=J) lo hi νT νP T C hT hC).reachProbability P i-
      (m:ℝ)*(((J+1:ℕ):ℝ)*δ)≤
      ∫ d,(preparedDiscretePolicy lo hi C (B d)).reachProbability P (policyQueryArrayLaw νP) i ∂O := by
  have h := discreteReported_observable_loss (J:=J) P νT νP f hf lo hi T C hT hC δ hRound
    (fun a => (preparedDiscretePolicy lo hi C a).reachProbability P (policyQueryArrayLaw νP) i)
    (measurable_preparedDiscreteReach P νP lo hi C hC i)
    (fun a => ⟨measureReal_nonneg,measureReal_le_one⟩)
  rw [discreteLearnerCore_reachProbability_eq_integral (J:=J) P νT νP lo hi T C hT hC i]
  exact h

include hf hT hC hRound in
/-- Reward and reach after reporting, with the clock loss absorbed into an
explicit constant. The premise is the guarantee of the actual core learner. -/
theorem discreteReported_guarantees_of_core (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (K Kclock : ℝ) (hClock : (m:ℝ)*(((J+1:ℕ):ℝ)*δ)≤Kclock/(m:ℝ))
    (hCore : optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤
        (discreteLearnerCore (J:=J) lo hi νT νP T C hT hC).expectedReward P ∧
      ∀ i : Fin n,optimalCompetitiveRatio-K/(m:ℝ)≤
        (discreteLearnerCore (J:=J) lo hi νT νP T C hT hC).reachProbability P i) :
    optimalCompetitiveRatio*P.expectedMaximum-(K+Kclock)/(m:ℝ)≤
      (∫ d,(preparedDiscreteRandomizedPolicy νP lo hi C hC (B d)).expectedReward P ∂O) ∧
    ∀ i : Fin n,optimalCompetitiveRatio-(K+Kclock)/(m:ℝ)≤
      ∫ d,(preparedDiscretePolicy lo hi C (B d)).reachProbability P (policyQueryArrayLaw νP) i ∂O := by
  have hCost : (K+Kclock)/(m:ℝ)=K/(m:ℝ)+Kclock/(m:ℝ) := by ring
  constructor
  · have h := discreteReported_reward_loss (J:=J) P νT νP f hf lo hi T C hT hC δ hRound hcap
    linarith only [h,hCore.1,hClock,hCost]
  · intro i
    have h := discreteReported_reach_loss (J:=J) P νT νP f hf lo hi T C hT hC δ hRound i
    linarith only [h,hCore.2 i,hClock,hCost]

end Coupling
end ProphetSecretary.Statistics.Calibration
