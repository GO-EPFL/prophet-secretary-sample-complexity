import ProphetSecretary.Reach.Clipping
import ProphetSecretary.Model.NumericalCompetitiveBound

/-!
# Finite bounded instances with arbitrarily small scalar gaps

First scale a reward-ratio near-minimizer to expected maximum one.
Cap at its optimal reward and transfer the excess to the duration
coefficient. Only the two weights are then normalized: the capped
offers are not rescaled. This is the finite construction in
`prop:critical-input`.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model

lemma exists_meanOne_reward_near_minimizer {ε : ℝ} (hε : 0<ε) :
    ∃ (n : ℕ) (P : Instance n),P.HasPositiveFiniteMaximum ∧ P.expectedMaximum=1 ∧
      optimalScalarValue P 1 0<optimalCompetitiveRatio+ε := by
  have hApprox : ∃ r∈{r | ∃ (n : ℕ) (P : Instance n),P.HasPositiveFiniteMaximum ∧
      r=optimalScalarValue P 1 0/P.expectedMaximum},r<optimalCompetitiveRatio+ε := by
    apply exists_lt_of_csInf_lt competitiveRatios_nonempty
    change optimalCompetitiveRatio<optimalCompetitiveRatio+ε
    linarith only [hε]
  obtain ⟨r,⟨n,Q,hQ,hr⟩,hRatio⟩ := hApprox
  let a := Q.expectedMaximum⁻¹
  have ha : 0<a := inv_pos.mpr hQ.2
  let P := Q.scale a ha.le
  have hP := Q.hasPositiveFiniteMaximum_scale a ha hQ
  have hMean : P.expectedMaximum=1 := by
    rw [Instance.scale_expectedMaximum]
    exact inv_mul_cancel₀ hQ.2.ne'
  have hScale := optimalScalarValue_scale Q a ha hQ.1 zero_le_one (le_refl (0:ℝ))
  have hValue := optimalScalarValue_smul Q hQ.1 ha.le zero_le_one (le_refl (0:ℝ))
  simp only [mul_one,mul_zero] at hValue
  have hVR : optimalScalarValue P 1 0=r := by
    rw [hScale,mul_one,hValue,hr]
    dsimp only [a]
    ring
  exact ⟨n,P,hP,hMean,hVR ▸ hRatio⟩

/-- Explicit fixed cap, mean and interior-weight bounds before the
finite instance is chosen. -/
theorem exists_finite_nearCritical_instance {ε : ℝ} (hε : 0<ε) (hεSmall : ε≤1/100) :
    ∃ (n : ℕ) (P : Instance n) (w : ℝ),
      (∀ i,∀ᵐ x ∂P.law i,x≤1) ∧ 1/4≤P.expectedMaximum ∧
      w∈Icc (1/8:ℝ) (7/8) ∧ normalizedScalarGap P w<ε := by
  obtain ⟨n,R,hR,hMean,hValue⟩ := exists_meanOne_reward_near_minimizer hε
  let v := optimalScalarValue R 1 0
  let H := R.clippingHeight 1 0
  let P := R.cap H
  let e := R.clippedDurationCoefficient H 1 0
  let w := 1/(1+e)
  have hv : v<3/4 := by
    change v<optimalCompetitiveRatio+ε at hValue
    linarith only [hValue,hεSmall,optimalCompetitiveRatio_le_seventyThreeHundredths]
  have hv0 : 0≤v := optimalScalarValue_nonnegative R hR.1 zero_le_one le_rfl
  have hH : (H:ℝ)=v := by
    rw [Instance.clippingHeight_coe R hR.1 zero_lt_one le_rfl,div_one]
  have hP := R.cap_integrable_maximum H hR.1
  have he0 : 0≤e := R.clippedDurationCoefficient_nonnegative H zero_le_one le_rfl
  have hClip : optimalScalarValue P 1 e≤v := R.clippedValue_le hR.1 zero_lt_one le_rfl
  have hev : e≤v := (durationWeight_le_optimalScalarValue P hP zero_le_one he0).trans hClip
  have hMP : P.expectedMaximum≤v := by
    have h := P.expectedMaximum_le_of_bounded H.coe_nonneg (R.cap_bounded H)
    rwa [hH] at h
  have hBench : 1≤P.expectedMaximum+e := by
    have h := R.expectedMaximum_le_cap_add_tailSum H hR.1
    rw [hMean] at h
    simpa only [e,Instance.clippedDurationCoefficient,zero_add,one_mul] using h
  have heLower : 1/4≤e := by linarith only [hBench,hMP,hv]
  have hMLower : 1/4≤P.expectedMaximum := by linarith only [hBench,hev,hv]
  have hDen : 0<1+e := by linarith only [he0]
  have hw0 : 0<w := one_div_pos.mpr hDen
  have hw1 : w≤1 := (div_le_one hDen).mpr (by linarith only [he0])
  have hwRange : w∈Icc (1/8:ℝ) (7/8) := by
    constructor
    · apply (le_div_iff₀ hDen).mpr
      linarith only [hev,hv]
    · apply (div_le_iff₀ hDen).mpr
      linarith only [heLower]
  have hwc : 1-w=w*e := by dsimp only [w]; field_simp; ring
  have hPV : optimalScalarValue P w (1-w)≤w*v := by
    rw [hwc]
    have hScale := optimalScalarValue_smul P hP hw0.le zero_le_one he0
    simp only [mul_one] at hScale
    rw [hScale]
    exact mul_le_mul_of_nonneg_left hClip hw0.le
  have hBenchW : w≤w*P.expectedMaximum+1-w := by
    have h := mul_le_mul_of_nonneg_left hBench hw0.le
    rw [mul_one] at h
    nlinarith only [h,hwc]
  have hVC : 0≤v-optimalCompetitiveRatio := by
    have h := optimalReward_ge_globalRatio R hR
    rw [hMean,mul_one] at h
    exact sub_nonneg.mpr h
  have hGap : normalizedScalarGap P w≤v-optimalCompetitiveRatio := by
    have hB := mul_le_mul_of_nonneg_left hBenchW optimalCompetitiveRatio_nonnegative
    have hDrop := mul_le_of_le_one_left hVC hw1
    unfold normalizedScalarGap scalarGap
    nlinarith only [hPV,hB,hDrop]
  refine ⟨n,P,w,?_,hMLower,hwRange,?_⟩
  · intro i
    filter_upwards [R.cap_bounded H i] with x hx
    rw [hH] at hx
    linarith only [hx,hv]
  · change v<optimalCompetitiveRatio+ε at hValue
    linarith only [hGap,hValue]

end ProphetSecretary.Model
