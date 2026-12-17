import ProphetSecretary.FixedHorizon.UpperPending
import ProphetSecretary.Probability.FourthMoment
import ProphetSecretary.Probability.MedianConfidence

/-!
# Count concentration at the split

This estimate concerns the actual clock count under the independent online
product distribution. It therefore also applies when the seed carries an
independent training array and the parameter chosen in validation.
-/

open MeasureTheory Set ProbabilityTheory
open ProphetSecretary.Model ProphetSecretary.Probability
open scoped Classical

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

lemma centeredCount_as_sum (s : ℝ) (u : Fin n → ℝ) :
    centeredCount s u = ∑ i, (s - early s (u i)) := by
  simp only [centeredCount, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem count_secondMoment (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let μ := Instance.clocksLaw n
    Integrable (fun u => (centeredCount s u)^2) μ ∧
      (∫ u, (centeredCount s u)^2 ∂μ) ≤ (n : ℝ) := by
  let μ := Instance.clocksLaw n
  let f := fun t => s - early s t
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j u => f (u j)
  have hf : Measurable f := measurable_const.sub (early_measurable s)
  have hev (j : Fin n) : Measurable (X j) := hf.comp (measurable_pi_apply j)
  have hb (j : Fin n) : ∀ᵐ u ∂μ, |X j u| ≤ 1 := by
    filter_upwards [] with u
    have ht := early_mem s (u j)
    change |s - early s (u j)| ≤ 1
    exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hind : iIndepFun X μ := iIndepFun_pi (fun _ => hf.aemeasurable)
  have hm (j : Fin n) : (∫ u, X j u ∂μ) = 0 := by
    have hmap := measurePreserving_eval (fun _ : Fin n => Instance.uniformClock) j
    have he := integral_map (μ := μ) (measurable_pi_apply j).aemeasurable
      hf.aestronglyMeasurable
    rw [show μ.map (fun u => u j) = Instance.uniformClock from hmap.map_eq] at he
    have hI : Integrable (early s) Instance.uniformClock :=
      Reach.integrable_of_ae_unit _ (early_measurable s).aestronglyMeasurable
        (Filter.Eventually.of_forall (early_mem s))
    refine he.symm.trans ?_
    dsimp only [f]
    rw [integral_sub (integrable_const _) hI, early_integral hs, integral_const,
      probReal_univ, one_smul, sub_self]
  have hp (j : Fin n) (k : ℕ) : (∫ u, X j u ^ k ∂μ) ≤ 1 := by
    have hi := integrable_pow_of_bound (hev j) zero_le_one (hb j) k
    have hle : (∫ u, X j u ^ k ∂μ) ≤ ∫ _u, (1 : ℝ) ∂μ := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [hb j] with u hu
      exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu)
    simpa using hle
  have h := centered_sum_moment_bounds Finset.univ X (fun _ => 1)
    hev hind hb hm (fun _ => zero_le_one) (fun j => hp j 2) (fun j => hp j 4)
  have hi := integrable_finsetSum_pow_of_bound Finset.univ X hev hb 2
  simp_rw [centeredCount_as_sum]
  refine ⟨hi, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    using h.1

theorem count_tail_probability (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {s width : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : 0 < width) :
    (P.worldLaw ν).real {ω : World n Seed | ¬ |centeredCount s ω.2.1| ≤ width / 8} ≤
      (n : ℝ) / (width / 8) ^ 2 := by
  let μ := P.worldLaw ν
  let f := fun ω : World n Seed => centeredCount s ω.2.1
  have hv := count_secondMoment n hs
  have hmap := P.world_clocks_measurePreserving ν
  have hi : Integrable (fun ω => (f ω - 0)^2) μ := by
    simp only [sub_zero]
    exact hmap.integrable_comp_of_integrable hv.1
  have hm : Measurable (fun u : Fin n → ℝ => (centeredCount s u)^2) :=
    (centeredCount_measurable s).pow_const 2
  have h2 : (∫ ω, (f ω - 0)^2 ∂μ) ≤ (n : ℝ) / (width / 8)^2 * (width / 8)^2 := by
    rw [div_mul_cancel₀ _ (by positivity : (width / 8)^2 ≠ 0)]
    simp only [sub_zero]
    have he := integral_map (μ := μ) hmap.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hmap.map_eq] at he
    exact he.symm.le.trans hv.2
  have h := failure_probability_le_of_mean_square μ f 0 (width / 8) _ (by positivity) hi h2
  simpa only [not_le, sub_zero, f, μ] using h

end

end ProphetSecretary.FixedHorizon
