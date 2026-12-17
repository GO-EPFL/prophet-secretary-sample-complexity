import ProphetSecretary.Reach.ReachIntegralBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Algebra for the hidden-duration two-law experiment

The signed testing payoff combines the scalar derivative with the centered
base duration excess. A second-moment bound pays for testing, and Young's
inequality pays for the fourth-root response error.
-/
namespace ProphetSecretary.Statistics

/-- Pointwise square control for the signed testing payoff. -/
lemma durationTesting_payoff_sq_le {t v DA E A K r : ℝ}
    (hA : 0≤A) (hK : 0≤K) (hr : 0≤r) (hDA : |DA|≤A) (hE : E^2≤K*r) :
    (t*DA-v*E)^2≤(2*(A^2+v^2*K))*(t^2+r) := by
  have hDA2 : DA^2≤A^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg DA) hA).mpr hDA
  have h₁ := mul_le_mul_of_nonneg_left hDA2 (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left hE (sq_nonneg v)
  have h₃ := sq_nonneg (t*DA+v*E)
  have h₄ := mul_nonneg (sq_nonneg A) hr
  have h₅ := mul_nonneg (mul_nonneg (sq_nonneg v) hK) (sq_nonneg t)
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

/-- Testing against the equal mixture costs half the mean regret and an
explicit squared Hellinger term. -/
lemma hellinger_testing_regret_cost {test M K r ζ t : ℝ}
    (hK : 0≤K) (hr : 0≤r) (hζ : 0≤ζ)
    (hMoment : M≤K*(t^2+r)) (hTest : |test|≤ζ*Real.sqrt M) :
    test≤r/2+K*ζ^2/2+t^2/2 := by
  have hQ : 0≤t^2+r := add_nonneg (sq_nonneg t) hr
  have hRoot := Real.sqrt_le_sqrt hMoment
  rw [Real.sqrt_mul hK] at hRoot
  have hMul := mul_le_mul_of_nonneg_left hRoot hζ
  have hAM := two_mul_le_add_sq (ζ*Real.sqrt K) (Real.sqrt (t^2+r))
  have hSq : (ζ*Real.sqrt K)^2=K*ζ^2 := by rw [mul_pow,Real.sq_sqrt hK]; ring
  rw [hSq,Real.sq_sqrt hQ] at hAM
  have hTest' := (le_abs_self test).trans (hTest.trans hMul)
  nlinarith only [hTest',hAM]

/-- A fourth-moment response bound gives the required `t^(4/3)` error. -/
lemma quarter_moment_cost {q r a t : ℝ} (hq : 0≤q) (hr : 0≤r)
    (ha : 0≤a) (ht : 0≤t) (hMoment : q^4≤r) :
    a*t*q≤r/2+(a^(4/3:ℝ))*t^(4/3:ℝ) := by
  have hpq : (4:ℝ).HolderConjugate (4/3:ℝ) := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hYoung := Real.young_inequality_of_nonneg hq (mul_nonneg ha ht) hpq
  rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,Real.mul_rpow ha ht] at hYoung
  have hPow : 0≤(a^(4/3:ℝ))*t^(4/3:ℝ) := mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg ht _)
  nlinarith only [hYoung,hMoment,hr,hPow]

/-- The two hidden duration signs combine into one fixed signed testing
payoff; the constant reference duration cancels exactly. -/
lemma hiddenDuration_signed_expansion {Ap Am Bp Bm δ rp rm DAp DAm B0p B0m DBp DBm Bstar t v CA CB : ℝ}
    (hv : 0≤v)
    (hAp : Ap≤δ-rp+t*DAp+CA*t^2) (hAm : Am≤δ-rm-t*DAm+CA*t^2)
    (hBp : B0p+t*DBp-CB*t^2≤Bp) (hBm : Bm≤B0m-t*DBm+CB*t^2) :
    (Ap-v*Bp+Am+v*Bm)/2≤δ-(rp+rm)/2+
      ((t*DAp-v*(B0p-Bstar))-(t*DAm-v*(B0m-Bstar)))/2-
      v*t*((DBp+DBm)/2)+(CA+v*CB)*t^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hBp hv
  have h₂ := mul_le_mul_of_nonneg_left hBm hv
  nlinarith only [hAp,hAm,h₁,h₂]

/-- Combining the actual testing and response estimates yields the excess
bound with all constants and small powers explicit. -/
theorem hiddenDuration_excess_bound {out δ r test response M K ζ q b D v t C : ℝ}
    (hr : 0≤r) (hK : 0≤K) (hζ : 0≤ζ) (hq : 0≤q) (hD : 0≤D) (hv : 0≤v) (ht : 0≤t)
    (hMoment : M≤K*(t^2+r)) (hTest : |test|≤ζ*Real.sqrt M)
    (hQuarter : q^4≤r) (hResponse : b-D*q≤response)
    (hExpansion : out≤δ-r+test-v*t*response+C*t^2) :
    out≤δ-v*b*t+K*ζ^2/2+((v*D)^(4/3:ℝ))*t^(4/3:ℝ)+(C+1/2)*t^2 := by
  have hTesting := hellinger_testing_regret_cost hK hr hζ hMoment hTest
  have hYoung := quarter_moment_cost hq hr (mul_nonneg hv hD) ht hQuarter
  have hResponse' := mul_le_mul_of_nonneg_left hResponse (mul_nonneg hv ht)
  nlinarith only [hExpansion,hTesting,hYoung,hResponse']

end ProphetSecretary.Statistics

namespace ProphetSecretary.Statistics

/-- Substitute the actual hard-budget training Hellinger estimate. -/
theorem hiddenDuration_excess_bound_of_training {out δ r test response M K ζ q b D v t C I : ℝ}
    (k : ℕ) (hr : 0≤r) (hK : 0≤K) (hζ : 0≤ζ) (hq : 0≤q) (hD : 0≤D) (hv : 0≤v) (ht : 0≤t)
    (hMoment : M≤K*(t^2+r)) (hTest : |test|≤ζ*Real.sqrt M)
    (hQuarter : q^4≤r) (hResponse : b-D*q≤response)
    (hExpansion : out≤δ-r+test-v*t*response+C*t^2)
    (hTraining : ζ^2≤2*(k:ℝ)*t^2*I) :
    out≤δ-v*b*t+((v*D)^(4/3:ℝ))*t^(4/3:ℝ)+(C+1/2+K*(k:ℝ)*I)*t^2 := by
  have h := hiddenDuration_excess_bound hr hK hζ hq hD hv ht hMoment hTest hQuarter hResponse hExpansion
  have hCost := mul_le_mul_of_nonneg_left hTraining (div_nonneg hK (by norm_num : (0:ℝ)≤2))
  have hScale : K*ζ^2/2≤K*(k:ℝ)*I*t^2 := by nlinarith only [hCost]
  nlinarith only [h,hScale]

end ProphetSecretary.Statistics

namespace ProphetSecretary.Statistics
open MeasureTheory Set
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two applications of the probability-space square-mean inequality control
the fourth power of the average fourth root of bounded regret. -/
theorem integral_quarterRoot_fourth_power_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ℝ) (hr : Measurable r) {R : ℝ}
    (hBound : ∀ᵐ x ∂μ,r x∈Icc (0:ℝ) R) :
    (∫ x,Real.sqrt (Real.sqrt (r x)) ∂μ)^4≤∫ x,r x ∂μ := by
  have hI : Integrable r μ := by
    apply Integrable.of_bound hr.aestronglyMeasurable R
    filter_upwards [hBound] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have hS : Integrable (fun x => Real.sqrt (r x)) μ := by
    apply Integrable.of_bound (Real.continuous_sqrt.measurable.comp hr).aestronglyMeasurable (Real.sqrt R)
    filter_upwards [hBound] with x hx
    simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hx.2
  have hQ : Integrable (fun x => Real.sqrt (Real.sqrt (r x))) μ := by
    apply Integrable.of_bound (Real.continuous_sqrt.measurable.comp
      (Real.continuous_sqrt.measurable.comp hr)).aestronglyMeasurable (Real.sqrt (Real.sqrt R))
    filter_upwards [hBound] with x hx
    simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx.2)
  have hS2 : Integrable (fun x => (Real.sqrt (r x))^2) μ :=
    hI.congr (hBound.mono fun x hx => (Real.sq_sqrt hx.1).symm)
  have hQ2 : Integrable (fun x => (Real.sqrt (Real.sqrt (r x)))^2) μ :=
    hS.congr (Filter.Eventually.of_forall fun x => (Real.sq_sqrt (Real.sqrt_nonneg (r x))).symm)
  have hJQ := ProphetSecretary.Reach.sq_integral_le_integral_sq μ hQ hQ2
  have hJS := ProphetSecretary.Reach.sq_integral_le_integral_sq μ hS hS2
  have heQ : (∫ x,(Real.sqrt (Real.sqrt (r x)))^2 ∂μ)=∫ x,Real.sqrt (r x) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => Real.sq_sqrt (Real.sqrt_nonneg (r x))
  have heS : (∫ x,(Real.sqrt (r x))^2 ∂μ)=∫ x,r x ∂μ := by
    apply integral_congr_ae
    exact hBound.mono fun x hx => Real.sq_sqrt hx.1
  rw [heQ] at hJQ
  rw [heS] at hJS
  have hSquare := mul_self_le_mul_self (sq_nonneg (∫ x,Real.sqrt (Real.sqrt (r x)) ∂μ)) hJQ
  have hFourth : (∫ x,Real.sqrt (Real.sqrt (r x)) ∂μ)^4≤(∫ x,Real.sqrt (r x) ∂μ)^2 := by
    nlinarith only [hSquare]
  exact hFourth.trans hJS

end ProphetSecretary.Statistics

namespace ProphetSecretary.Statistics
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrating the pointwise derivative and duration-gap controls supplies
both integrability and the testing-payoff second moment. -/
theorem durationTesting_payoff_secondMoment_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r DA E : Ω → ℝ) (hRI : Integrable r μ) (hDA : Measurable DA) (hE : Measurable E)
    {A K v t : ℝ} (hA : 0≤A) (hK : 0≤K)
    (hBound : ∀ᵐ x ∂μ,0≤r x ∧ |DA x|≤A ∧ (E x)^2≤K*r x) :
    Integrable (fun x => (t*DA x-v*E x)^2) μ ∧
      (∫ x,(t*DA x-v*E x)^2 ∂μ)≤(2*(A^2+v^2*K))*(t^2+∫ x,r x ∂μ) := by
  let C := 2*(A^2+v^2*K)
  have hM : Measurable (fun x => (t*DA x-v*E x)^2) :=
    ((measurable_const.mul hDA).sub (measurable_const.mul hE)).pow_const 2
  have hDomI : Integrable (fun x => C*(t^2+r x)) μ :=
    ((integrable_const (t^2)).add hRI).const_mul C
  have hPoint : ∀ᵐ x ∂μ,(t*DA x-v*E x)^2≤C*(t^2+r x) :=
    hBound.mono fun x hx => durationTesting_payoff_sq_le hA hK hx.1 hx.2.1 hx.2.2
  have hFI : Integrable (fun x => (t*DA x-v*E x)^2) μ := by
    apply hDomI.mono' hM.aestronglyMeasurable
    filter_upwards [hPoint] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (t*DA x-v*E x))] using hx
  refine ⟨hFI,?_⟩
  have h := integral_mono_ae hFI hDomI hPoint
  rw [integral_const_mul,integral_add (integrable_const (t^2)) hRI,
    integral_const,probReal_univ,one_smul] at h
  exact h

end ProphetSecretary.Statistics
