import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-! # Moments of an average of six independent copies -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProphetSecretary.Analysis

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def sixAverage (f : Ω → ℝ) (x : Fin 6 → Ω) : ℝ := (1/6)*∑ j : Fin 6, f (x j)

lemma measurable_sixAverage {f : Ω → ℝ} (hf : Measurable f) : Measurable (sixAverage f) :=
  (Finset.measurable_sum Finset.univ (fun j _ => hf.comp (measurable_pi_apply j))).const_mul _

lemma memLp_sixAverage {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    MemLp (sixAverage f) 2 (Measure.pi fun _ : Fin 6 => μ) :=
  (memLp_finsetSum Finset.univ (fun j _ => hf.comp_measurePreserving (measurePreserving_eval _ j))).const_mul _

lemma integral_sixAverage {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ x, sixAverage f x ∂Measure.pi (fun _ : Fin 6 => μ))=∫ x, f x ∂μ := by
  unfold sixAverage
  rw [integral_const_mul,integral_finsetSum]
  · have h (j : Fin 6) : (∫ x : Fin 6 → Ω, f (x j) ∂Measure.pi (fun _ => μ))=∫ x, f x ∂μ :=
      (measurePreserving_eval (fun _ : Fin 6 => μ) j).hasLaw.integral_comp hf.aestronglyMeasurable
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · intro j _
    exact (measurePreserving_eval _ j).integrable_comp_of_integrable hf

lemma variance_sixAverage {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    variance (sixAverage f) (Measure.pi fun _ : Fin 6 => μ)=(variance f μ)/6 := by
  unfold sixAverage
  rw [variance_const_mul]
  · have h := variance_sum_pi (μ := fun _ : Fin 6 => μ) (X := fun _ => f) (fun _ => hf)
    change variance (fun x : Fin 6 → Ω => ∑ j, f (x j)) (Measure.pi fun _ => μ)=
      ∑ _j : Fin 6, variance f μ at h
    rw [h]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

lemma variance_independent_six_averages {Ψ : Type*} [MeasurableSpace Ψ]
    (ν : Measure Ψ) [IsProbabilityMeasure ν] {f : Ω → ℝ} {g : Ψ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    variance (fun q : (Fin 6 → Ω) × (Fin 6 → Ψ) => sixAverage f q.1+(1/4:ℝ)*sixAverage g q.2)
      ((Measure.pi fun _ : Fin 6 => μ).prod (Measure.pi fun _ : Fin 6 => ν))=
      variance f μ/6+variance g ν/96 := by
  have hF := memLp_sixAverage μ hf
  have hG := (memLp_sixAverage ν hg).const_mul (1/4:ℝ)
  rw [variance_add_prod hF hG,variance_const_mul,variance_sixAverage μ hf,variance_sixAverage ν hg]
  ring

lemma variance_le_sq_error {f : Ω → ℝ} (hf : MemLp f 2 μ) (v : ℝ) :
    variance f μ≤∫ x, (f x-v)^2 ∂μ := by
  have h := variance_eq_sub (hf.sub (memLp_const v))
  change variance (fun x => f x-v) μ = (∫ x, (f x-v)^2 ∂μ)-(∫ x, f x-v ∂μ)^2 at h
  rw [variance_sub_const hf.aestronglyMeasurable] at h
  change variance f μ=(∫ x, (f x-v)^2 ∂μ)-(∫ x, f x-v ∂μ)^2 at h
  linarith only [h,sq_nonneg (∫ x, f x-v ∂μ)]

lemma integral_square_sub_le {f : Ω → ℝ} (hf : MemLp f 2 μ) (v : ℝ) :
    (∫ x, f x ∂μ-v)^2≤∫ x, (f x-v)^2 ∂μ := by
  have h := variance_eq_sub (hf.sub (memLp_const v))
  change variance (fun x => f x-v) μ = (∫ x, (f x-v)^2 ∂μ)-(∫ x, f x-v ∂μ)^2 at h
  rw [variance_sub_const hf.aestronglyMeasurable, integral_sub (hf.integrable (by norm_num)) (integrable_const v)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have hn := variance_nonneg f μ
  change variance f μ=(∫ x, (f x-v)^2 ∂μ)-(∫ x, f x ∂μ-v)^2 at h
  linarith only [h,hn]

end ProphetSecretary.Analysis
