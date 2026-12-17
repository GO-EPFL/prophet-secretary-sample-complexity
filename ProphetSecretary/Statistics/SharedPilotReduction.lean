import ProphetSecretary.Statistics.SharedPilotBranches
import ProphetSecretary.Analysis.OuterReductionAverage

/-!
# The shared-pilot outer reduction

The supplied bounded learner is fixed before the unknown laws. One
shared pilot controls both the positive count and the normalized mean.
The final loss has a dimension-independent coefficient.
-/

open MeasureTheory Set
open scoped Classical NNReal
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Analysis
variable {n m : ℕ}

theorem reduction_of_bounded_guarantees (hn : 0<n) (hm : 268435456≤m) (L : Learner n (2*m))
    {C K : ℝ} (hK : 0≤K) (hC : 0≤C) (hCupper : C≤127/128) (hρ : 0≤C-65536*K/(m:ℝ))
    (hBounded : ∀ Q : Instance n,
      (1/65536≤Q.expectedMaximum ∧ Q.expectedMaximum≤1/64) → Q.positiveCount≤2*Real.log (m:ℝ) →
      (∀ i, ∀ᵐ x ∂Q.law i, x≤1) →
      (∀ᵐ ω : (L.randomizedPolicy Q).World ∂Q.worldLaw (L.randomizedPolicy Q).seedLaw,
        L.policy.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1) ∧
      (C*Q.expectedMaximum-K/(m:ℝ)≤L.expectedReward Q) ∧
      (∀ i, C-K/(m:ℝ)≤L.reachProbability Q i))
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw) :
    (C-(65536*K+3*C)/(m:ℝ))*P.expectedMaximum≤(learner (by omega) L).expectedReward P := by
  let hm1 : 1≤m := by omega
  let G := goodPilot P hn hm1
  have hD : 0≤65536*K := mul_nonneg (by norm_num) hK
  have hGood (a : Observed n m) (ha : a∈G) :
      C*(P.retainedAtTag (outerCutoff m hm1 a)).expectedMaximum-
        (65536*K)*P.expectedMaximum/(m:ℝ)≤conditionalReward P hm1 L a := by
    let s := ofLex (scaleTagged hn hm1 a)
    have hs : 0≤s.1 := scaleGood_nonnegative P hn hm1 a ha.2
    have hScale : scaleValue hm1 a=s.1 := by
      rw [scaleValue,dif_pos hn,max_eq_right hs]
    have hq := (scaleGood_iff P hn hm1 a).mp ha.2
    have hCount := ha.1
    have hM := P.retainedAtTag_expectedMaximum_le hP (outerCutoff m hm1 a)
    have hM0 := (P.retainedAtTag (outerCutoff m hm1 a)).expectedMaximum_nonnegative
    by_cases hB : scaleValue hm1 a=0
    · have hRaw : s.1=0 := hScale.symm.trans hB
      have hZero := goodPilot_zero_scale P hP hn hm1 a ha hRaw
      rw [conditionalReward_zero P hP hm1 L a hB]
      have hRet := ((firstPositivePolicy n).taggedRetainedPullback_expectedReward_ge P hP (outerCutoff m hm1 a))
      have hTrans := ((firstPositivePolicy n).taggedRetainedPullback (outerCutoff m hm1 a)).pullbackSeed_expectedReward
        (freshInputLaw P m L) (zeroSeedMap L) (zeroSeedMap_measurePreserving P (outerCutoff m hm1 a) L).measurable
        (zeroSeedMap_measurePreserving P (outerCutoff m hm1 a) L) P
      change _≤(fixedZeroResponse P (outerCutoff m hm1 a) L).expectedReward P
      rw [show (fixedZeroResponse P (outerCutoff m hm1 a) L).expectedReward P=
        ((firstPositivePolicy n).taggedRetainedPullback (outerCutoff m hm1 a)).expectedReward P from hTrans]
      have hCM := mul_le_mul_of_nonneg_right hCupper hM0
      have hLoss : 0≤(65536*K)*P.expectedMaximum/(m:ℝ) :=
        div_nonneg (mul_nonneg hD P.expectedMaximum_nonnegative) (Nat.cast_nonneg m)
      linarith only [hZero,hRet,hCM,hLoss]
    · have hBpos : 0<scaleValue hm1 a := lt_of_le_of_ne (scaleValue_nonnegative hm1 a) (Ne.symm hB)
      have hRaw : 0<s.1 := hScale ▸ hBpos
      let B : ℝ≥0 := ⟨s.1,hs⟩
      let H := Instance.sharedPilotCap B
      have hH : (0:ℝ)<H := by change 0<128*s.1; positivity
      have hCap : observedCap hm1 a=H := by
        apply congrArg Instance.sharedPilotCap
        apply Subtype.ext
        exact hScale
      have hPilot := P.retained_sharedPilot_scale hP (outerCutoff m hm1 a) s
        (cutoff_le_scale hn hm1 a) hs hq hRaw
      have hMean : 1/65536≤(transformedInstance P (outerCutoff m hm1 a) H).expectedMaximum ∧
          (transformedInstance P (outerCutoff m hm1 a) H).expectedMaximum≤1/64 := by
        rw [transformedInstance_expectedMaximum P _ H hH]
        exact ⟨hPilot.1,hPilot.2.1⟩
      have hCount' := (transformedInstance_positiveCount_le P (outerCutoff m hm1 a) hH).trans hCount
      have hPos := positivePilot_reward_of_bounded_guarantees P hP (outerCutoff m hm1 a) B hRaw L
        hK hρ hMean hCount' hBounded
      rw [conditionalReward_positive P hP hm1 L a hBpos,hCap,
        fixedRawResponse_expectedReward P m (by omega) _ H hH L]
      have hErr : (65536*K/(m:ℝ))*(P.retainedAtTag (outerCutoff m hm1 a)).expectedMaximum≤
          (65536*K/(m:ℝ))*P.expectedMaximum :=
        mul_le_mul_of_nonneg_left hM (div_nonneg hD (Nat.cast_nonneg m))
      have hAlg : (65536*K/(m:ℝ))*P.expectedMaximum=(65536*K)*P.expectedMaximum/(m:ℝ) := by ring
      rw [hAlg] at hErr
      nlinarith only [hPos,hErr]
  have hAvg := outer_reduction_average (outerCutoffDataLaw P m) hm1 hC hD P.expectedMaximum_nonnegative
    (measurableSet_goodPilot P hn hm1) (by simpa only [G] using goodPilot_probability_failure P hn hm)
    (outerCutoff_retainedMaximum_integrable P hP m hm1) (integrable_conditionalReward P hP hm1 L)
    (fun a => P.retainedAtTag_expectedMaximum_le hP (outerCutoff m hm1 a))
    (conditionalReward_nonnegative P hm1 L) hGood (outerCutoff_retainedMaximum_mean P hP m hm1)
  rw [integral_conditionalReward P hP hm1 L] at hAvg
  exact hAvg

end ProphetSecretary.Statistics.SharedPilot
