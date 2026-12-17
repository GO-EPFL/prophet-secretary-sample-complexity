import ProphetSecretary.Statistics.DiscreteFairRankLearner
import ProphetSecretary.Model.RankLearnerToClock
import ProphetSecretary.Model.OuterFirstPositive
import ProphetSecretary.Model.LearnerMixture

/-! # The bounded finite-bit learner as an admissible clock rule

The internal numerical clock annotations are generated from finite random bits.
The rank-to-clock transport uses the actual arrival ranks only; it preserves
reward and reach and every fixed-value decision on every training outcome.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

section FixedActions
variable {n m J : ℕ} [NeZero m] {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed]
  (ν : Measure (DiscreteRankInput n m J ℝ TSeed PSeed)) [IsProbabilityMeasure ν]
  (lo hi : ℝ) (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => target p.1 p.2.1 p.2.2))
  (hP : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))

lemma discreteRankLearnerCore_fixedAction (v : ℝ) (b : Bool)
    (h : ∀ (j : Fin (J+1)) p t i H,(discreteFamilyPolicy lo hi estimate j).decide p t i v H=b) :
    ∀ y r t i H,(discreteRankLearnerCore lo hi ν target estimate hT hP).rankToClock.policy.decide (y,r) t i v H=b := by
  intro y r t i H
  change (discreteRankLearnerCore lo hi ν target estimate hT hP).policy.decide (y,r)
    (currentRankFromClock i H) i v (rankHistoryFromClock i H)=b
  rw [show (discreteRankLearnerCore lo hi ν target estimate hT hP).policy.decide (y,r) (currentRankFromClock i H) i v (rankHistoryFromClock i H)=
    (rankDiscreteSamplePolicy lo hi target estimate).decide (y,r) (currentRankFromClock i H) i v (rankHistoryFromClock i H) from
      RankLearner.ofComputedSamplePolicy_decide _ _ _ _ _ _ _ _ _ _]
  exact h _ _ _ _ _
end FixedActions

noncomputable def fairDiscreteClockLearner (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμHi : μ₀≤1/64) (n m : ℕ) : Learner n (2*m) :=
  if h : 2≤m ∧ 0<n then
    letI : NeZero n := ⟨Nat.ne_of_gt h.2⟩
    letI : NeZero m := ⟨by omega⟩
    let hz := discreteLowerCoefficient_bounds hμ₀ hμHi
    (fairDiscreteRankLearnerCore n m (familyGridSize m (discreteLowerCoefficient μ₀) (1/4))
      (discreteLowerCoefficient μ₀) hz.1 hz.2.le (familyGridSize_pos (NeZero.pos m) hz.2) h.1).rankToClock
  else Learner.noTraining (firstPositivePolicy n)

lemma fairDiscreteClockLearner_fixedAction (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμHi : μ₀≤1/64) (n m : ℕ)
    (v : ℝ) (b : Bool)
    (hFamily : ∀ {n m J : ℕ} [NeZero m] {PSeed : Type} (lo hi : ℝ)
      (estimate : ContinuationEstimator n m PSeed) (j : Fin (J+1)) p t i H,
      (discreteFamilyPolicy lo hi estimate j).decide p t i v H=b)
    (hFirst : (if 0<v then true else false)=b) :
    ∀ (p : Reservoir n (2*m) × (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).Seed) t i H,
      (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).policy.decide p t i v H=b := by
  by_cases h : 2≤m ∧ 0<n
  · letI : NeZero n := ⟨Nat.ne_of_gt h.2⟩
    letI : NeZero m := ⟨by omega⟩
    let hz := discreteLowerCoefficient_bounds hμ₀ hμHi
    have he : fairDiscreteClockLearner μ₀ hμ₀ hμHi n m=
      (fairDiscreteRankLearnerCore n m (familyGridSize m (discreteLowerCoefficient μ₀) (1/4))
        (discreteLowerCoefficient μ₀) hz.1 hz.2.le (familyGridSize_pos (NeZero.pos m) hz.2) h.1).rankToClock := dif_pos h
    rw [he]
    rintro ⟨y,r⟩ t i H
    apply discreteRankLearnerCore_fixedAction (n:=n) (m:=m)
    · exact measurable_discreteFairTargetCall _ _ _ _
    · exact measurable_publicCalibrationKeyFairCall _ _ _ _
    · exact hFamily (n:=n) (m:=m) _ _ _
  · have he : fairDiscreteClockLearner μ₀ hμ₀ hμHi n m=Learner.noTraining (k:=2*m) (firstPositivePolicy n) := dif_neg h
    rw [he]
    rintro ⟨y,r⟩ t i H
    rw [Learner.noTraining_decide]
    exact hFirst

lemma fairDiscreteClockLearner_accepts_cap (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμHi : μ₀≤1/64) (n m : ℕ) :
    ∀ (p : Reservoir n (2*m) × (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).Seed) t i H,
      (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).policy.decide p t i 1 H=true := by
  apply fairDiscreteClockLearner_fixedAction
  · intro n m J _ PSeed lo hi estimate j p t i H
    exact discreteFamilyPolicy_accepts_cap lo hi estimate j p t i H
  · norm_num

lemma fairDiscreteClockLearner_rejects_zero (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμHi : μ₀≤1/64) (n m : ℕ) :
    ∀ (p : Reservoir n (2*m) × (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).Seed) t i H,
      (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).policy.decide p t i 0 H=false := by
  apply fairDiscreteClockLearner_fixedAction
  · intro n m J _ PSeed lo hi estimate j p t i H
    exact discreteFamilyPolicy_rejects_zero lo hi estimate j p t i H
  · norm_num

lemma fairDiscreteClockLearner_acceptsReachedCap (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμHi : μ₀≤1/64) (n m : ℕ)
    (p : Reservoir n (2*m) × (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).Seed) (x u : Fin n → ℝ) :
    (fairDiscreteClockLearner μ₀ hμ₀ hμHi n m).policy.AcceptsReachedCap 1 p x u := by
  intro i _ hx
  unfold Policy.action
  rw [hx]
  exact fairDiscreteClockLearner_accepts_cap μ₀ hμ₀ hμHi n m p _ i _

/-- The actual finite-bit bounded learner, with no numerical confidence premise. -/
theorem fairDiscreteClockLearner_bounded (μ μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀μ : μ₀≤μ) (hμHi : μ<1/64) :
    ∃ K : ℝ,0<K ∧ ∀ (n m : ℕ),1≤m → ∀ P : Instance n,
      (∀ i,∀ᵐ x ∂P.law i,x≤1) → μ≤P.expectedMaximum → P.expectedMaximum≤1/64 →
      P.positiveCount≤2*Real.log (m:ℝ) →
      let L := fairDiscreteClockLearner μ₀ hμ₀ (hμ₀μ.trans hμHi.le) n m
      optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤L.expectedReward P ∧
        ∀ i,optimalCompetitiveRatio-K/(m:ℝ)≤L.reachProbability P i := by
  obtain ⟨K₀,hK₀,hMain⟩ := fairDiscreteRankLearnerCore_bounded μ μ₀ hμ₀ hμ₀μ hμHi
  let K := max K₀ 1
  refine ⟨K,hK₀.trans_le (le_max_left _ _),?_⟩
  intro n m hm P hcap hMean hM hCount
  have hμ : 0<μ := hμ₀.trans_le hμ₀μ
  have hn : 0<n := P.size_positive_of_expectedMaximum_positive (hμ.trans_le hMean)
  have hmR : (0:ℝ)<m := Nat.cast_pos.mpr (by omega)
  by_cases hm2 : 2≤m
  · letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    letI : NeZero m := ⟨by omega⟩
    have hz := discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)
    let L := fairDiscreteRankLearnerCore n m (familyGridSize m (discreteLowerCoefficient μ₀) (1/4))
      (discreteLowerCoefficient μ₀) hz.1 hz.2.le (familyGridSize_pos (NeZero.pos m) hz.2) hm2
    have hCore := hMain n m hm2 P hcap hMean hM hCount
    change optimalCompetitiveRatio*P.expectedMaximum-K₀/(m:ℝ)≤L.expectedReward P ∧
      ∀ i,optimalCompetitiveRatio-K₀/(m:ℝ)≤L.reachProbability P i at hCore
    rw [fairDiscreteClockLearner,dif_pos (show 2≤m ∧ 0<n from ⟨hm2,hn⟩)]
    have hDiv := div_le_div_of_nonneg_right (le_max_left K₀ 1) hmR.le
    change optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤L.rankToClock.expectedReward P ∧
      ∀ i,optimalCompetitiveRatio-K/(m:ℝ)≤L.rankToClock.reachProbability P i
    rw [L.rankToClock_expectedReward]
    exact ⟨(sub_le_sub_left hDiv _).trans hCore.1,fun i => by
      rw [L.rankToClock_reachProbability]
      exact (sub_le_sub_left hDiv _).trans (hCore.2 i)⟩
  · have hm1 : m=1 := by omega
    let L := fairDiscreteClockLearner μ₀ hμ₀ (hμ₀μ.trans hμHi.le) n m
    have hK1 : 1≤K := le_max_right _ _
    have hDiv : K/(m:ℝ)=K := by rw [hm1]; norm_num
    have hCM : optimalCompetitiveRatio*P.expectedMaximum≤1 := by
      have h := mul_nonneg (sub_nonneg.mpr optimalCompetitiveRatio_le_one) P.expectedMaximum_nonnegative
      nlinarith only [h,hM]
    have hR : 0≤L.expectedReward P := (L.randomizedPolicy P).expectedReward_nonnegative P
    have hq (i : Fin n) : 0≤L.reachProbability P i := measureReal_nonneg
    rw [hDiv]
    exact ⟨by linarith only [hCM,hK1,hR],fun i => by linarith only [optimalCompetitiveRatio_le_one,hK1,hq i]⟩

end ProphetSecretary.Statistics.Calibration
