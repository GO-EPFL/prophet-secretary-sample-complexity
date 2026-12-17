import ProphetSecretary.FixedHorizon.JackpotRate
import ProphetSecretary.Statistics.HellingerExperimentBound
import ProphetSecretary.Probability.BinaryPosterior

/-!
# Averaging the two hidden duration signs

The same frozen-policy functions are integrated under the two training laws.
Their mixture controls regret and duration response; testing controls the
signed difference of the base scalar derivative and duration excess.
-/
open MeasureTheory Set
namespace ProphetSecretary.Statistics
open ProphetSecretary.Probability
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measure-level form of the duration experiment estimate. Its testing,
Taylor and response premises are supplied by the actual likelihood model. -/
theorem duration_binary_average_with_regret (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Ap Am Bp Bm B0 DA DB r : Ω → ℝ)
    (hApI : Integrable Ap μ) (hAmI : Integrable Am ν) (hBpI : Integrable Bp μ) (hBmI : Integrable Bm ν)
    (hB0pI : Integrable B0 μ) (hB0mI : Integrable B0 ν)
    (hDBpI : Integrable DB μ) (hDBmI : Integrable DB ν)
    (hB0M : Measurable B0) (hDAM : Measurable DA) (hrM : Measurable r)
    {δ Bstar A KB b D v t CA CB ζ I R : ℝ} (k : ℕ)
    (hA : 0≤A) (hKB : 0≤KB) (hD : 0≤D) (hv : 0≤v) (ht : 0≤t) (hζ : 0≤ζ)
    (hrRange : ∀ x,r x∈Icc (0:ℝ) R)
    (hDA : ∀ x,|DA x|≤A) (hB0 : ∀ x,(B0 x-Bstar)^2≤KB*r x)
    (hDB : ∀ x,b-D*Real.sqrt (Real.sqrt (r x))≤DB x)
    (hAp : ∀ x,Ap x≤δ-r x+t*DA x+CA*t^2)
    (hAm : ∀ x,Am x≤δ-r x-t*DA x+CA*t^2)
    (hBp : ∀ x,B0 x+t*DB x-CB*t^2≤Bp x)
    (hBm : ∀ x,Bm x≤B0 x-t*DB x+CB*t^2)
    (hTest :
      let f := fun x => t*DA x-v*(B0 x-Bstar)
      |((∫ x,f x ∂μ)-(∫ x,f x ∂ν))/2|≤ζ*Real.sqrt (((∫ x,(f x)^2 ∂μ)+(∫ x,(f x)^2 ∂ν))/2))
    (hTraining : ζ^2≤2*(k:ℝ)*t^2*I) :
    ((∫ x,Ap x-v*Bp x ∂μ)+(∫ x,Am x+v*Bm x ∂ν))/2 +
      (∫ x,r x ∂binaryMixture μ ν) / 4 ≤
      δ-v*b*t+((v*D)^(4/3:ℝ))*t^(4/3:ℝ)+
        (CA+v*CB+1/2+(2*(A^2+v^2*KB))*(k:ℝ)*I)*t^2 := by
  let η := binaryMixture μ ν
  let f := fun x => t*DA x-v*(B0 x-Bstar)
  let K := 2*(A^2+v^2*KB)
  let rbar := ∫ x,r x ∂η
  let qbar := ∫ x,Real.sqrt (Real.sqrt (r x)) ∂η
  let response := ∫ x,DB x ∂η
  let test := ((∫ x,f x ∂μ)-(∫ x,f x ∂ν))/2
  let M := ∫ x,(f x)^2 ∂η
  have hK : 0≤K := by dsimp only [K]; positivity
  have hrI (ξ : Measure Ω) [IsProbabilityMeasure ξ] : Integrable r ξ := by
    apply Integrable.of_bound hrM.aestronglyMeasurable R
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hrRange x).1] using (hrRange x).2
  have hDAI (ξ : Measure Ω) [IsProbabilityMeasure ξ] : Integrable DA ξ :=
    Integrable.of_bound hDAM.aestronglyMeasurable A (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hDA x)
  have hDBI : Integrable DB η := by
    exact hDBpI.smul_measure_nnreal.add_measure hDBmI.smul_measure_nnreal
  have hQI : Integrable (fun x => Real.sqrt (Real.sqrt (r x))) η := by
    apply Integrable.of_bound (Real.continuous_sqrt.measurable.comp
      (Real.continuous_sqrt.measurable.comp hrM)).aestronglyMeasurable (Real.sqrt (Real.sqrt R))
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hrRange x).2)
  have hr0 : 0≤rbar := integral_nonneg fun x => (hrRange x).1
  have hq0 : 0≤qbar := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hQuarter : qbar^4≤rbar := integral_quarterRoot_fourth_power_le η r hrM
    (Filter.Eventually.of_forall hrRange)
  have hResponse : b-D*qbar≤response := by
    have h := integral_mono ((integrable_const b).sub (hQI.const_mul D)) hDBI hDB
    change (∫ x,b-D*Real.sqrt (Real.sqrt (r x)) ∂η)≤response at h
    rw [integral_sub (integrable_const b) (hQI.const_mul D),integral_const_mul,
      integral_const,probReal_univ,one_smul] at h
    exact h
  have hBGapM : Measurable (fun x => B0 x-Bstar) := hB0M.sub_const Bstar
  have hMoment (ξ : Measure Ω) [IsProbabilityMeasure ξ] : Integrable (fun x => (f x)^2) ξ ∧
      (∫ x,(f x)^2 ∂ξ)≤K*(t^2+∫ x,r x ∂ξ) :=
    durationTesting_payoff_secondMoment_le ξ r DA (fun x => B0 x-Bstar) (hrI ξ) hDAM hBGapM hA hKB
      (Filter.Eventually.of_forall fun x => ⟨(hrRange x).1,hDA x,hB0 x⟩)
  have hMomentBar : M≤K*(t^2+rbar) := (hMoment η).2
  have hTest' : |test|≤ζ*Real.sqrt M := by
    have hMix := integral_binaryMixture (hMoment μ).1 (hMoment ν).1
    have hEq : M=((∫ x,(f x)^2 ∂μ)+(∫ x,(f x)^2 ∂ν))/2 := by
      change (∫ x,(f x)^2 ∂binaryMixture μ ν)=_
      rw [hMix]
      ring
    rw [hEq]
    exact hTest
  have hApMean : (∫ x,Ap x ∂μ)≤δ-(∫ x,r x ∂μ)+t*(∫ x,DA x ∂μ)+CA*t^2 := by
    have h := integral_mono hApI (((integrable_const δ).sub (hrI μ)).add
      ((hDAI μ).const_mul t) |>.add (integrable_const (CA*t^2))) hAp
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [integral_add (f:=fun x => δ-r x+t*DA x) (g:=fun _ => CA*t^2)
      (((integrable_const δ).sub (hrI μ)).add ((hDAI μ).const_mul t)) (integrable_const _),
      integral_add (f:=fun x => δ-r x) (g:=fun x => t*DA x)
        ((integrable_const δ).sub (hrI μ)) ((hDAI μ).const_mul t),
      integral_sub (integrable_const δ) (hrI μ),integral_const_mul,
      integral_const,integral_const,probReal_univ,one_smul,one_smul] at h
    exact h
  have hAmMean : (∫ x,Am x ∂ν)≤δ-(∫ x,r x ∂ν)-t*(∫ x,DA x ∂ν)+CA*t^2 := by
    have h := integral_mono hAmI ((((integrable_const δ).sub (hrI ν)).sub
      ((hDAI ν).const_mul t)).add (integrable_const (CA*t^2))) hAm
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [integral_add (f:=fun x => δ-r x-t*DA x) (g:=fun _ => CA*t^2)
      (((integrable_const δ).sub (hrI ν)).sub ((hDAI ν).const_mul t)) (integrable_const _),
      integral_sub (f:=fun x => δ-r x) (g:=fun x => t*DA x)
        ((integrable_const δ).sub (hrI ν)) ((hDAI ν).const_mul t),
      integral_sub (integrable_const δ) (hrI ν),integral_const_mul,
      integral_const,integral_const,probReal_univ,one_smul,one_smul] at h
    exact h
  have hBpMean : (∫ x,B0 x ∂μ)+t*(∫ x,DB x ∂μ)-CB*t^2≤∫ x,Bp x ∂μ := by
    have h := integral_mono ((hB0pI.add (hDBpI.const_mul t)).sub (integrable_const (CB*t^2))) hBpI hBp
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [integral_sub (f:=fun x => B0 x+t*DB x) (g:=fun _ => CB*t^2)
      (hB0pI.add (hDBpI.const_mul t)) (integrable_const _),
      integral_add hB0pI (hDBpI.const_mul t),integral_const_mul,
      integral_const,probReal_univ,one_smul] at h
    exact h
  have hBmMean : (∫ x,Bm x ∂ν)≤(∫ x,B0 x ∂ν)-t*(∫ x,DB x ∂ν)+CB*t^2 := by
    have h := integral_mono hBmI ((hB0mI.sub (hDBmI.const_mul t)).add (integrable_const (CB*t^2))) hBm
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [integral_add (f:=fun x => B0 x-t*DB x) (g:=fun _ => CB*t^2)
      (hB0mI.sub (hDBmI.const_mul t)) (integrable_const _),
      integral_sub hB0mI (hDBmI.const_mul t),integral_const_mul,
      integral_const,probReal_univ,one_smul] at h
    exact h
  have hfP : (∫ x,f x ∂μ)=t*(∫ x,DA x ∂μ)-v*((∫ x,B0 x ∂μ)-Bstar) := by
    change (∫ x,t*DA x-v*(B0 x-Bstar) ∂μ)=_
    rw [integral_sub (f:=fun x => t*DA x) (g:=fun x => v*(B0 x-Bstar))
      ((hDAI μ).const_mul t) ((hB0pI.sub (integrable_const Bstar)).const_mul v),
      integral_const_mul,integral_const_mul,integral_sub hB0pI (integrable_const Bstar),
      integral_const,probReal_univ,one_smul]
  have hfM : (∫ x,f x ∂ν)=t*(∫ x,DA x ∂ν)-v*((∫ x,B0 x ∂ν)-Bstar) := by
    change (∫ x,t*DA x-v*(B0 x-Bstar) ∂ν)=_
    rw [integral_sub (f:=fun x => t*DA x) (g:=fun x => v*(B0 x-Bstar))
      ((hDAI ν).const_mul t) ((hB0mI.sub (integrable_const Bstar)).const_mul v),
      integral_const_mul,integral_const_mul,integral_sub hB0mI (integrable_const Bstar),
      integral_const,probReal_univ,one_smul]
  have hrbar : rbar=((∫ x,r x ∂μ)+(∫ x,r x ∂ν))/2 := by
    rw [show rbar=∫ x,r x ∂binaryMixture μ ν from rfl,integral_binaryMixture (hrI μ) (hrI ν)]
    ring
  have hDBbar : response=((∫ x,DB x ∂μ)+(∫ x,DB x ∂ν))/2 := by
    rw [show response=∫ x,DB x ∂binaryMixture μ ν from rfl,integral_binaryMixture hDBpI hDBmI]
    ring
  have hExpansion : ((∫ x,Ap x-v*Bp x ∂μ)+(∫ x,Am x+v*Bm x ∂ν))/2≤
      δ-rbar+test-v*t*response+(CA+v*CB)*t^2 := by
    rw [integral_sub hApI (hBpI.const_mul v),integral_add hAmI (hBmI.const_mul v),
      integral_const_mul,integral_const_mul,hrbar,hDBbar]
    dsimp only [test]
    rw [hfP,hfM]
    convert hiddenDuration_signed_expansion (Bstar:=Bstar) hv hApMean hAmMean hBpMean hBmMean using 1
    ring
  have h := ProphetSecretary.FixedHorizon.jackpot_binary_upper
    (excess := rbar/4) (J := 0) k hr0 hK hζ hq0 hD hv ht hMomentBar hTest'
    hQuarter hResponse hExpansion hTraining (by simp)
  refine h.trans (le_of_eq ?_)
  dsimp only [K]
  ring

end ProphetSecretary.Statistics
