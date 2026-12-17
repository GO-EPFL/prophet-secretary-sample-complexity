import ProphetSecretary.Probability.LikelihoodTilt
import ProphetSecretary.Analysis.BernoulliVoidComparison

/-!
# Square-root affinity of finite product tilts

The two signs of a centered product tilt have mean-one densities.
Their square-root affinity factors over coordinates. Summing the
coordinate affinity deficits gives the dimension-independent
Hellinger bound needed for the complete training array.
-/

open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace ProphetSecretary.Probability
variable {ι : Type*} [Fintype ι]

noncomputable def finiteTiltDensity (h : ι → ℝ → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i,tiltFactor (h i) t (x i)

noncomputable def tiltSquareRootAffinity (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x,Real.sqrt (1-t^2*(h x)^2) ∂μ

lemma one_sub_square_le_sqrt (a : ℝ) : 1-a^2≤Real.sqrt (1-a^2) := by
  by_cases h : 0≤1-a^2
  · apply Real.le_sqrt_of_sq_le
    have h1 : 1-a^2≤1 := by nlinarith only [sq_nonneg a]
    simpa only [pow_two] using mul_le_of_le_one_right h h1
  · exact (not_le.mp h).le.trans (Real.sqrt_nonneg _)

lemma integrable_affinityFactor (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ → ℝ) (hh : Measurable h) (t : ℝ) :
    Integrable (fun x => Real.sqrt (1-t^2*(h x)^2)) μ := by
  have hMeas : Measurable (fun x => Real.sqrt (1-t^2*(h x)^2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_const.mul (hh.pow_const 2)))
  apply Integrable.of_bound hMeas.aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma tiltSquareRootAffinity_mem_unit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ → ℝ) (hh : Measurable h) (t : ℝ) : tiltSquareRootAffinity μ h t∈Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg (fun _ => Real.sqrt_nonneg _)
  · have hI := integral_mono (integrable_affinityFactor μ h hh t) (integrable_const (1:ℝ)) (fun x =>
      Real.sqrt_le_one.mpr (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    change (∫ x,Real.sqrt (1-t^2*(h x)^2) ∂μ)≤1
    simpa only [integral_const,probReal_univ,one_smul] using hI

lemma one_sub_tiltSquareRootAffinity_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ᵐ x ∂μ,|h x|≤1) (t : ℝ) :
    1-tiltSquareRootAffinity μ h t≤t^2*(∫ x,(h x)^2 ∂μ) := by
  have hI := integrable_pow_of_bound hh zero_le_one hb 2
  have hBound := integral_mono ((integrable_const (1:ℝ)).sub (hI.const_mul (t^2)))
    (integrable_affinityFactor μ h hh t) (fun x => by
      change 1-t^2*(h x)^2≤Real.sqrt (1-t^2*(h x)^2)
      have hs := one_sub_square_le_sqrt (t*h x)
      simpa only [mul_pow] using hs)
  change (∫ x,1-t^2*(h x)^2 ∂μ)≤tiltSquareRootAffinity μ h t at hBound
  rw [integral_sub (integrable_const _) (hI.const_mul _),integral_const,probReal_univ,one_smul,integral_const_mul] at hBound
  linarith only [hBound]

lemma finiteTiltDensity_integrable (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : ι → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1) (t : ℝ) :
    Integrable (finiteTiltDensity h t) (Measure.pi μ) :=
  Integrable.fintype_prod (fun i => integrable_tiltFactor (hh i) (hb i) t)

lemma integral_finiteTiltDensity (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : ι → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1)
    (hm : ∀ i,(∫ x,h i x ∂μ i)=0) (t : ℝ) : (∫ x,finiteTiltDensity h t x ∂Measure.pi μ)=1 := by
  change (∫ x : ι → ℝ,∏ i,tiltFactor (h i) t (x i) ∂Measure.pi μ)=1
  rw [integral_fintype_prod_eq_prod]
  have hMean (i : ι) : (∫ x,tiltFactor (h i) t x ∂μ i)=1 := by
    have hi : Integrable (h i) (μ i) := Integrable.of_bound (hh i).aestronglyMeasurable 1
      (by simpa only [Real.norm_eq_abs] using hb i)
    unfold tiltFactor
    rw [integral_add (integrable_const _) (hi.const_mul t),integral_const,integral_const_mul,hm i,
      probReal_univ,one_smul,mul_zero,add_zero]
  simp_rw [hMean]
  exact Finset.prod_const_one

end ProphetSecretary.Probability
