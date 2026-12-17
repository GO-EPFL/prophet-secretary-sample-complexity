import ProphetSecretary.Statistics.DiscreteKeyParameters
import ProphetSecretary.Model.OuterFirstPositive
import ProphetSecretary.Model.LearnerMixture

/-!
# A concrete independent-key bounded learner

All scalar calls have public tolerances and independent seed banks.
The target and validation use the same finite coefficient grid. Budgets
zero or one, and the empty instance, use the no-training first-positive
rule. The statistical guarantee has no oracle or confidence premise.
-/

set_option maxHeartbeats 1400000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

noncomputable def keyDiscreteLearnerCore (n m J : ℕ) [NeZero n] [NeZero m]
    (lo : ℝ) (hJ : 0<J) : Learner n (2*m) :=
  let pT := discreteTargetFailureBudget m J
  let hpT := discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ
  let pP := discretePolicyFailureBound n m J
  let hpP := discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ
  discreteLearnerCore (J:=J) lo (1/4)
    (calibrationKeyPlannerSeedLaw n m (1/(m:ℝ)) pT hpT)
    (calibrationKeyPlannerSeedLaw n m (discretePolicyAccuracy m lo) pP hpP)
    (calibrationKeyTargetCall (1/(m:ℝ)) pT hpT)
    (calibrationKeyPlannerCall (discretePolicyAccuracy m lo) pP hpP)
    (measurable_calibrationKeyTargetCall _ _ hpT) (measurable_calibrationKeyPlannerCall _ _ hpP)

noncomputable def keyDiscreteLearner (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀Hi : μ₀≤1/64) (n m : ℕ) : Learner n (2*m) :=
  if h : 2≤m ∧ 0<n then
    letI : NeZero n := ⟨Nat.ne_of_gt h.2⟩
    letI : NeZero m := ⟨by omega⟩
    let lo := discreteLowerCoefficient μ₀
    let hz := discreteLowerCoefficient_bounds hμ₀ hμ₀Hi
    keyDiscreteLearnerCore n m (familyGridSize m lo (1/4)) lo (familyGridSize_pos (NeZero.pos m) hz.2)
  else Learner.noTraining (firstPositivePolicy n)

section GenericCaps
variable {n m J : ℕ} [NeZero m] {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed]
  (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
  (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
  (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))

lemma discreteLearnerCore_accepts_cap (y : Reservoir n (2*m)) (r : DiscreteCalibratedSeed n m J TSeed PSeed)
    (t : ℝ) (i : Fin n) (H : History n) :
    (discreteLearnerCore (J:=J) lo hi νT νP targetEstimate policyEstimate hT hC).policy.decide (y,r) t i 1 H=true := by
  rw [show (discreteLearnerCore (J:=J) lo hi νT νP targetEstimate policyEstimate hT hC).policy.decide (y,r) t i 1 H=
    (discreteSamplePolicy lo hi targetEstimate policyEstimate).decide (y,r) t i 1 H from Learner.ofComputedSamplePolicy_decide _ _ _ _ _ _ _ _ _ _]
  exact discreteFamilyPolicy_accepts_cap lo hi policyEstimate _ _ t i H

lemma discreteLearnerCore_rejects_zero (y : Reservoir n (2*m)) (r : DiscreteCalibratedSeed n m J TSeed PSeed)
    (t : ℝ) (i : Fin n) (H : History n) :
    (discreteLearnerCore (J:=J) lo hi νT νP targetEstimate policyEstimate hT hC).policy.decide (y,r) t i 0 H=false := by
  rw [show (discreteLearnerCore (J:=J) lo hi νT νP targetEstimate policyEstimate hT hC).policy.decide (y,r) t i 0 H=
    (discreteSamplePolicy lo hi targetEstimate policyEstimate).decide (y,r) t i 0 H from Learner.ofComputedSamplePolicy_decide _ _ _ _ _ _ _ _ _ _]
  exact discreteFamilyPolicy_rejects_zero lo hi policyEstimate _ _ t i H

end GenericCaps

lemma keyDiscreteLearner_accepts_cap (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀Hi : μ₀≤1/64) (n m : ℕ) :
    ∀ (p : Reservoir n (2*m) × (keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m).Seed) (t : ℝ) (i : Fin n) (H : History n),
      (keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m).policy.decide p t i 1 H=true := by
  by_cases h : 2≤m ∧ 0<n
  · letI : NeZero n := ⟨Nat.ne_of_gt h.2⟩
    letI : NeZero m := ⟨by omega⟩
    let hz := discreteLowerCoefficient_bounds hμ₀ hμ₀Hi
    have he : keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m=
        keyDiscreteLearnerCore n m (familyGridSize m (discreteLowerCoefficient μ₀) (1/4)) (discreteLowerCoefficient μ₀)
          (familyGridSize_pos (NeZero.pos m) hz.2) := dif_pos h
    rw [he]
    rintro ⟨y,r⟩ t i H
    let J := familyGridSize m (discreteLowerCoefficient μ₀) (1/4)
    have hJ : 0<J := familyGridSize_pos (NeZero.pos m) hz.2
    exact discreteLearnerCore_accepts_cap _ _ _ _ _ _
      (measurable_calibrationKeyTargetCall _ _ (discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ))
      (measurable_calibrationKeyPlannerCall _ _ (discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ)) y r t i H
  · have he : keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m=Learner.noTraining (k:=2*m) (firstPositivePolicy n) := dif_neg h
    rw [he]
    rintro ⟨y,r⟩ t i H
    rw [Learner.noTraining_decide]
    change (if (0:ℝ)<1 then true else false)=true
    norm_num

lemma keyDiscreteLearner_rejects_zero (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀Hi : μ₀≤1/64) (n m : ℕ) :
    ∀ (p : Reservoir n (2*m) × (keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m).Seed) (t : ℝ) (i : Fin n) (H : History n),
      (keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m).policy.decide p t i 0 H=false := by
  by_cases h : 2≤m ∧ 0<n
  · letI : NeZero n := ⟨Nat.ne_of_gt h.2⟩
    letI : NeZero m := ⟨by omega⟩
    let hz := discreteLowerCoefficient_bounds hμ₀ hμ₀Hi
    have he : keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m=
        keyDiscreteLearnerCore n m (familyGridSize m (discreteLowerCoefficient μ₀) (1/4)) (discreteLowerCoefficient μ₀)
          (familyGridSize_pos (NeZero.pos m) hz.2) := dif_pos h
    rw [he]
    rintro ⟨y,r⟩ t i H
    let J := familyGridSize m (discreteLowerCoefficient μ₀) (1/4)
    have hJ : 0<J := familyGridSize_pos (NeZero.pos m) hz.2
    exact discreteLearnerCore_rejects_zero _ _ _ _ _ _
      (measurable_calibrationKeyTargetCall _ _ (discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ))
      (measurable_calibrationKeyPlannerCall _ _ (discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ)) y r t i H
  · have he : keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m=Learner.noTraining (k:=2*m) (firstPositivePolicy n) := dif_neg h
    rw [he]
    rintro ⟨y,r⟩ t i H
    rw [Learner.noTraining_decide]
    change (if (0:ℝ)<0 then true else false)=false
    norm_num

lemma keyDiscreteLearner_acceptsReachedCap (μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀Hi : μ₀≤1/64) (n m : ℕ)
    (p : Reservoir n (2*m) × (keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m).Seed) (x u : Fin n → ℝ) :
    (keyDiscreteLearner μ₀ hμ₀ hμ₀Hi n m).policy.AcceptsReachedCap 1 p x u := by
  intro i _ hx
  unfold Policy.action
  rw [hx]
  exact keyDiscreteLearner_accepts_cap μ₀ hμ₀ hμ₀Hi n m p _ i _

/-- `upbayes:theorem` for an actual law-independent independent-key
learner. No optimization or confidence conclusion remains as an assumption. -/
theorem keyDiscreteLearner_bounded (μ μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀μ : μ₀≤μ) (hμHi : μ<1/64) :
    ∃ K : ℝ,0<K ∧ ∀ (n m : ℕ),1≤m → ∀ P : Instance n,
      (∀ i,∀ᵐ x ∂P.law i,x≤1) → μ≤P.expectedMaximum → P.expectedMaximum≤1/64 →
      P.positiveCount≤2*Real.log (m:ℝ) →
      let L := keyDiscreteLearner μ₀ hμ₀ (hμ₀μ.trans hμHi.le) n m
      optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤L.expectedReward P ∧
        ∀ i : Fin n,optimalCompetitiveRatio-K/(m:ℝ)≤L.reachProbability P i := by
  obtain ⟨K₀,hK₀,hMain⟩ := exists_discrete_bounded_constant μ μ₀ hμ₀ hμ₀μ hμHi
  let K := max K₀ 1
  have hK : 0<K := hK₀.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro n m hm P hcap hMean hM hCount
  have hμ : 0<μ := hμ₀.trans_le hμ₀μ
  have hP := P.integrable_maximum_of_bounded hcap
  have hn : 0<n := by
    by_contra h
    have hn0 : n=0 := by omega
    subst n
    have hs := P.expectedMaximum_le_totalFirstMoment hP
    simp only [Instance.totalFirstMoment,Finset.univ_eq_empty,Finset.sum_empty] at hs
    linarith only [hs,hMean,hμ]
  have hmR : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<1) hm)
  by_cases hm2 : 2≤m
  · letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    letI : NeZero m := ⟨by omega⟩
    let lo := discreteLowerCoefficient μ₀
    have hz := discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)
    let J := familyGridSize m lo (1/4)
    have hJ : 0<J := familyGridSize_pos (NeZero.pos m) hz.2
    let pT := discreteTargetFailureBudget m J
    let hpT := discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ
    let pP := discretePolicyFailureBound n m J
    let hpP := discretePolicyFailureBudget_mem n m J hn (NeZero.pos m) hJ
    let νT := calibrationKeyPlannerSeedLaw n m (1/(m:ℝ)) pT hpT
    let νP := calibrationKeyPlannerSeedLaw n m (discretePolicyAccuracy m lo) pP hpP
    let T := calibrationKeyTargetCall (n:=n) (m:=m) (1/(m:ℝ)) pT hpT
    let C := calibrationKeyPlannerCall (n:=n) (m:=m) (discretePolicyAccuracy m lo) pP hpP
    have hT := measurable_calibrationKeyTargetCall (n:=n) (m:=m) (1/(m:ℝ)) pT hpT
    have hC := measurable_calibrationKeyPlannerCall (n:=n) (m:=m) (discretePolicyAccuracy m lo) pP hpP
    have hUnit : ∀ᵐ q ∂P.reservoirLaw m,∀ i l,q i l∈Icc (0:ℝ) 1 := by
      simp only [ae_all_iff]
      intro i l
      exact (P.reservoir_coordinate_measurePreserving m i l).quasiMeasurePreserving.ae ((P.nonnegative i).and (hcap i))
    have hTargetConf : 2≤m → ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
        νT.real {s | 1/(m:ℝ)< |T (calibratedReservoir q) (familyCoefficient lo (1/4) J j.val) s-
          optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo (1/4) J j.val)|}≤pT := by
      intro _ j
      filter_upwards [hUnit] with q hq
      exact calibrationKeyTargetCall_correct (1/(m:ℝ)) pT (inverseSampleAccuracy_mem m hm2) hpT
        (calibratedReservoir q) (calibratedReservoir_unit q hq)
        ((calibratedReservoir_design_count q).trans (calibratedCountCutoff_le_targetCountCutoff m))
        _ ⟨hz.1.le.trans (familyCoefficient_range hz.2.le J j.val).1,(familyCoefficient_range hz.2.le J j.val).2.trans (by norm_num)⟩
    have hPolicyConf : 2≤m → ∀ q : Reservoir n m,(∀ i l,0≤q i l) → (∀ i l,q i l≤1) →
        ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
          νP.real {s | discretePolicyAccuracy m lo < |C (calibratedReservoir q) A u z s-
            (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤pP := by
      intro _ q hq0 hq1 A u z hu hz'
      exact calibrationKeyPlannerCall_correct _ _ (discretePolicyAccuracy_mem m (NeZero.pos m) hz.1 hz.2.le) hpP
        (calibratedReservoir q) (calibratedReservoir_unit q (fun i l => ⟨hq0 i l,hq1 i l⟩))
        ((calibratedReservoir_design_count q).trans (calibratedCountCutoff_le_targetCountCutoff m)) A u z hu hz'
    have hCore := hMain n m J P hcap hMean hM hCount _ _ νT νP T C hT hC hJ (Nat.le_ceil _) hTargetConf hPolicyConf
    have hWeaken := div_le_div_of_nonneg_right (le_max_left K₀ 1) hmR.le
    have hBig : 2≤m ∧ 0<n := ⟨hm2,hn⟩
    rw [keyDiscreteLearner,dif_pos hBig]
    exact ⟨(sub_le_sub_left hWeaken _).trans hCore.1,fun i => (sub_le_sub_left hWeaken _).trans (hCore.2 i)⟩
  · have hm1 : m=1 := by omega
    let L := keyDiscreteLearner μ₀ hμ₀ (hμ₀μ.trans hμHi.le) n m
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
