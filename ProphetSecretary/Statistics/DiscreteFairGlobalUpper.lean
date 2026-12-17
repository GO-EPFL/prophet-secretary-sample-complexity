import ProphetSecretary.Statistics.DiscreteFairBounded
import ProphetSecretary.Statistics.SharedPilotBudget

/-!
# Shared-pilot bounds with the finite-bit bounded learner

One pilot and two fresh bounded-learning blocks use at most `3m`
samples per distribution. All constants precede the instance size and
unknown laws. The budget-indexed learner uses `m=floor(k/3)` and a
no-training first-positive branch for small budgets or the empty instance.
-/

set_option maxHeartbeats 1400000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable def boundedFairLearner (n m : ℕ) : Learner n (2*m) :=
  fairDiscreteClockLearner boundedMeanFloor boundedMeanFloor_positive boundedMeanFloor_lt_upper.le n m

noncomputable def threeBlockFairLearner (n m : ℕ) : Learner n (sampleBudget m) :=
  if hm : 1≤m then learner hm (boundedFairLearner n m) else Learner.noTraining (firstPositivePolicy n)

lemma threeBlockFairLearner_hardBudget (n m : ℕ)
    (r : (threeBlockFairLearner n m).Seed) (y : Reservoir n (sampleBudget m)) (i : Fin n) :
    requests (trainingTranscript (threeBlockFairLearner n m).request r y) i≤3*m := by
  simpa only [sampleBudget_eq] using (threeBlockFairLearner n m).hard_budget r y i

noncomputable def fairBudgetLearner (n k : ℕ) : Learner n k :=
  if _h : 2≤k/3 ∧ 0<n then
    (threeBlockFairLearner n (k/3)).padBudget (sampleBudget_div_three_le k)
  else Learner.noTraining (firstPositivePolicy n)

/-- Concrete bounded reward, reach and cap guarantees, with a single
constant fixed before every size, budget and unknown product law. -/
theorem exists_boundedFairLearner_constant :
    ∃ K : ℝ,0<K ∧ ∀ (n m : ℕ),1≤m → ∀ Q : Instance n,
      (1/65536≤Q.expectedMaximum ∧ Q.expectedMaximum≤1/64) → Q.positiveCount≤2*Real.log (m:ℝ) →
      (∀ i,∀ᵐ x ∂Q.law i,x≤1) →
      (∀ᵐ ω : ((boundedFairLearner n m).randomizedPolicy Q).World ∂Q.worldLaw ((boundedFairLearner n m).randomizedPolicy Q).seedLaw,
        (boundedFairLearner n m).policy.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1) ∧
      (optimalCompetitiveRatio*Q.expectedMaximum-K/(m:ℝ)≤(boundedFairLearner n m).expectedReward Q) ∧
      (∀ i,optimalCompetitiveRatio-K/(m:ℝ)≤(boundedFairLearner n m).reachProbability Q i) := by
  obtain ⟨K,hK,hAll⟩ := fairDiscreteClockLearner_bounded boundedMeanFloor boundedMeanFloor boundedMeanFloor_positive le_rfl boundedMeanFloor_lt_upper
  refine ⟨K,hK,?_⟩
  intro n m hm Q hMean hCount hcap
  have h := hAll n m hm Q hcap hMean.1 hMean.2 hCount
  refine ⟨Filter.Eventually.of_forall (fun ω => ?_),h.1,h.2⟩
  exact fairDiscreteClockLearner_acceptsReachedCap boundedMeanFloor boundedMeanFloor_positive boundedMeanFloor_lt_upper.le n m ω.2.2 ω.1 ω.2.1

/-- Actual finite-instance reward guarantee for the learner with one
shared pilot and two fresh bounded-learning blocks. -/
theorem exists_threeBlockFairLearner_rate :
    ∃ D : ℝ,0<D ∧ ∃ m₀ : ℕ,2≤m₀ ∧ ∀ (n m : ℕ),0<n → m₀≤m →
      ∀ P : Instance n,Integrable Instance.maximum P.valuesLaw →
      (optimalCompetitiveRatio-D/(m:ℝ))*P.expectedMaximum≤
        (threeBlockFairLearner n m).expectedReward P := by
  obtain ⟨K,hK,hBounded⟩ := exists_boundedFairLearner_constant
  let D := 65536*K+3*optimalCompetitiveRatio
  have hD : 0<D := by dsimp [D]; have hC := optimalCompetitiveRatio_nonnegative; positivity
  refine ⟨D,hD,keyRequiredScale K,by have h := keyRequiredScale_large K; omega,?_⟩
  intro n m hn hm P hP
  have hmBig : 268435456≤m := (keyRequiredScale_large K).trans hm
  rw [threeBlockFairLearner,dif_pos (show 1≤m by omega)]
  exact reduction_of_bounded_guarantees hn hmBig (boundedFairLearner n m) hK.le optimalCompetitiveRatio_nonnegative
    (optimalCompetitiveRatio_le_threeQuarters.trans (by norm_num)) (keyRequiredScale_ratio hm)
    (hBounded n m (by omega)) P hP

/-- `upouter:theorem`, without a runtime premise: an actual fixed
learner family for every hard integer budget and finite instance size. -/
theorem fairBudgetLearner_sample_upper :
    ∃ K : ℝ,0<K ∧ ∀ k : ℕ,1≤k → ∀ n : ℕ,
      (fairBudgetLearner n k).Guarantees (optimalCompetitiveRatio-K/(k:ℝ)) := by
  obtain ⟨D,hD,m₀,hm₀,hRate⟩ := exists_threeBlockFairLearner_rate
  let K := 6*D+3*(m₀:ℝ)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro k hk n P hP
  have hkR : (0:ℝ)<k := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<1) hk)
  by_cases hLarge : 3*m₀≤k
  · have hm : m₀≤k/3 := by omega
    have hn : 0<n := P.size_pos_of_expectedMaximum_pos hP.2
    have hBranch : 2≤k/3 ∧ 0<n := ⟨hm₀.trans hm,hn⟩
    have hError : D/((k/3:ℕ):ℝ)≤K/(k:ℝ) :=
      (deficit_div_three_le (by omega : 6≤k) hD.le).trans
        (div_le_div_of_nonneg_right (by dsimp [K]; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg m₀)) : 6*D≤K) hkR.le)
    rw [fairBudgetLearner,dif_pos hBranch,Learner.padBudget_expectedReward]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hError optimalCompetitiveRatio) hP.2.le).trans
      (hRate n (k/3) hn hm P hP.1)
  · have hkSmall : (k:ℝ)≤3*(m₀:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hLarge))
    have hConst : (k:ℝ)≤K := by dsimp [K]; linarith only [hkSmall,hD]
    have hRatio : 1≤K/(k:ℝ) := (one_le_div hkR).mpr hConst
    have hCoeff : optimalCompetitiveRatio-K/(k:ℝ)≤0 := by linarith only [hRatio,optimalCompetitiveRatio_le_one]
    exact (mul_nonpos_of_nonpos_of_nonneg hCoeff P.expectedMaximum_nonnegative).trans
      (((fairBudgetLearner n k).randomizedPolicy P).expectedReward_nonnegative P)

/-- Matching upper sample order with an explicit ceiling budget. -/
theorem fair_epsilon_sample_upper :
    ∃ K : ℝ,0<K ∧ ∀ ε : ℝ,0<ε →
      FeasibleBudget ε (Nat.ceil (K/ε)) ∧ sampleComplexity ε≤(Nat.ceil (K/ε):ℕ∞) ∧
        (ε<1 → (Nat.ceil (K/ε):ℝ)≤(K+1)/ε) := by
  obtain ⟨K,hK,hUpper⟩ := fairBudgetLearner_sample_upper
  refine ⟨K,hK,?_⟩
  intro ε hε
  let k := Nat.ceil (K/ε)
  have hk : 0<k := Nat.ceil_pos.mpr (div_pos hK hε)
  have hkR : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have hError : K/(k:ℝ)≤ε := by
    apply (div_le_iff₀ hkR).mpr
    have h := (div_le_iff₀ hε).mp (Nat.le_ceil (K/ε))
    simpa only [mul_comm] using h
  have hFeasible : FeasibleBudget ε k := by
    refine ⟨fun n => fairBudgetLearner n k,?_⟩
    intro n P hP
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hError optimalCompetitiveRatio) P.expectedMaximum_nonnegative).trans
      (hUpper k hk n P hP)
  refine ⟨hFeasible,sInf_le ⟨k,hFeasible,rfl⟩,?_⟩
  intro hε1
  apply (le_div_iff₀ hε).mpr
  have hCeil : (k:ℝ)≤K/ε+1 := (Nat.ceil_lt_add_one (div_nonneg hK.le hε.le)).le
  have hMul := mul_le_mul_of_nonneg_right hCeil hε.le
  rw [add_mul,div_mul_cancel₀ _ hε.ne',one_mul] at hMul
  exact hMul.trans (add_le_add le_rfl hε1.le)

end ProphetSecretary.Statistics.SharedPilot
