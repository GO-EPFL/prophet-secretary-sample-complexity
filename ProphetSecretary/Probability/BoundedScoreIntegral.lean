import ProphetSecretary.Probability.CauchySchwarz
import ProphetSecretary.Probability.LikelihoodTilt
import ProphetSecretary.Reach.Pending
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.HasLaw

/-!
# Bounded observable expectations against complete scores

Independence and centering identify the complete score's second moment
with the sum of marginal score variances. A bounded observable therefore
has a score expectation controlled by its bound times the square root
of that information, with no factor for the number of identities.
-/

open MeasureTheory Set Filter
namespace ProphetSecretary.Probability
open ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

theorem boundedObservable_score_integral_le (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0)
    (G : World n Seed → ℝ) (hG : Measurable G) {B : ℝ} (hB : 0≤B)
    (hBound : ∀ᵐ ω ∂P.worldLaw ν,|G ω|≤B) :
    |∫ ω,completeScore g ω.1*G ω ∂P.worldLaw ν|≤B*Real.sqrt (information P.law g) := by
  have hZ : MemLp (completeScore g) 2 P.valuesLaw :=
    (memLp_two_iff_integrable_sq (measurable_completeScore hg).aestronglyMeasurable).mpr
      (completeScore_integrable_pow P.law g hg hb 2)
  have hProj : MeasurePreserving (fun ω : World n Seed => ω.1) (P.worldLaw ν) P.valuesLaw := measurePreserving_fst
  have hZW : MemLp (fun ω : World n Seed => completeScore g ω.1) 2 (P.worldLaw ν) := hZ.comp_measurePreserving hProj
  have hGLp : MemLp G 2 (P.worldLaw ν) := MemLp.of_bound hG.aestronglyMeasurable B
    (by simpa only [Real.norm_eq_abs] using hBound)
  have hZ2 : (∫ ω : World n Seed,(completeScore g ω.1)^2 ∂P.worldLaw ν)=information P.law g :=
    (hProj.hasLaw.integral_comp ((measurable_completeScore hg).pow_const 2).aestronglyMeasurable).trans
      (completeScore_secondMoment P.law g hg hb hm)
  have hG2 : (∫ ω,(G ω)^2 ∂P.worldLaw ν)≤B^2 := by
    have h := integral_mono_ae hGLp.integrable_sq (integrable_const (B^2)) (by
      filter_upwards [hBound] with ω hω
      have hSq := pow_le_pow_left₀ (abs_nonneg (G ω)) hω 2
      simpa only [sq_abs] using hSq)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hCS := abs_integral_mul_le_sqrt_sq (P.worldLaw ν) hZW hGLp
  rw [hZ2] at hCS
  calc
    _ ≤ Real.sqrt (information P.law g)*Real.sqrt (∫ ω,(G ω)^2 ∂P.worldLaw ν) := hCS
    _ ≤ Real.sqrt (information P.law g)*Real.sqrt (B^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG2) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq hB,mul_comm]

end ProphetSecretary.Probability
