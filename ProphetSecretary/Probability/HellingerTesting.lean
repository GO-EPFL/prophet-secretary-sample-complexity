import ProphetSecretary.Probability.CauchySchwarz
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Two-distribution testing by square-root densities

Factoring the difference of two nonnegative densities gives a
Cauchy--Schwarz bound in their squared Hellinger distance and the
mean-square payoff under their equal mixture. The payoff is fixed
as a function of the observations and does not see the hidden sign.
-/

open MeasureTheory Filter
namespace ProphetSecretary.Probability
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The testing inequality used in `thm:bayes`, before substituting
the product training densities. All integrability obligations are explicit. -/
theorem hellinger_signed_integral_le (μ : Measure Ω) (p q f : Ω → ℝ)
    (hp : Measurable p) (hq : Measurable q) (hf : Measurable f)
    (hp0 : ∀ᵐ x ∂μ,0≤p x) (hq0 : ∀ᵐ x ∂μ,0≤q x)
    (hpI : Integrable p μ) (hqI : Integrable q μ)
    (hMix : Integrable (fun x => (p x+q x)*(f x)^2) μ) :
    |∫ x,f x*(p x-q x)/2 ∂μ|≤
      Real.sqrt (∫ x,(Real.sqrt (p x)-Real.sqrt (q x))^2 ∂μ)*
        Real.sqrt ((∫ x,(p x+q x)*(f x)^2 ∂μ)/2) := by
  let F := fun x => Real.sqrt (p x)-Real.sqrt (q x)
  let G := fun x => (Real.sqrt (p x)+Real.sqrt (q x))*f x/2
  have hFM : Measurable F := (Real.continuous_sqrt.measurable.comp hp).sub (Real.continuous_sqrt.measurable.comp hq)
  have hGM : Measurable G :=
    (((Real.continuous_sqrt.measurable.comp hp).add (Real.continuous_sqrt.measurable.comp hq)).mul hf).div_const 2
  have hFSq : Integrable (fun x => (F x)^2) μ := by
    apply (hpI.add hqI).mono' (hFM.pow_const 2).aestronglyMeasurable
    filter_upwards [hp0,hq0] with x hxP hxQ
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hP := Real.sq_sqrt hxP
    have hQ := Real.sq_sqrt hxQ
    have hCross := mul_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x))
    change (Real.sqrt (p x)-Real.sqrt (q x))^2≤p x+q x
    nlinarith only [hP,hQ,hCross]
  have hGSqBound : ∀ᵐ x ∂μ,(G x)^2≤((p x+q x)*(f x)^2)/2 := by
    filter_upwards [hp0,hq0] with x hxP hxQ
    have hP := Real.sq_sqrt hxP
    have hQ := Real.sq_sqrt hxQ
    have hSum : (Real.sqrt (p x)+Real.sqrt (q x))^2≤2*(p x+q x) := by
      nlinarith only [hP,hQ,sq_nonneg (Real.sqrt (p x)-Real.sqrt (q x))]
    have hScaled := mul_le_mul_of_nonneg_right hSum (sq_nonneg (f x))
    change ((Real.sqrt (p x)+Real.sqrt (q x))*f x/2)^2≤((p x+q x)*(f x)^2)/2
    nlinarith only [hScaled]
  have hGSq : Integrable (fun x => (G x)^2) μ := by
    apply (hMix.div_const 2).mono' (hGM.pow_const 2).aestronglyMeasurable
    filter_upwards [hGSqBound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq hFM.aestronglyMeasurable).mpr hFSq
  have hG : MemLp G 2 μ := (memLp_two_iff_integrable_sq hGM.aestronglyMeasurable).mpr hGSq
  have hFactor : (fun x => F x*G x)=ᵐ[μ](fun x => f x*(p x-q x)/2) := by
    filter_upwards [hp0,hq0] with x hxP hxQ
    calc
      _ = ((Real.sqrt (p x))^2-(Real.sqrt (q x))^2)*f x/2 := by dsimp only [F,G]; ring
      _ = _ := by rw [Real.sq_sqrt hxP,Real.sq_sqrt hxQ]; ring
  have hSecond := integral_mono_ae hGSq (hMix.div_const 2) hGSqBound
  rw [integral_div] at hSecond
  have hCS := abs_integral_mul_le_sqrt_sq μ hF hG
  rw [integral_congr_ae hFactor] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSecond) (Real.sqrt_nonneg _))

end ProphetSecretary.Probability
