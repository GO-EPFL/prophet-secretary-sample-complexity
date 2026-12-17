import ProphetSecretary.Probability.CenteredRangeScore
import Mathlib.Probability.Moments.Variance

/-!
# Centered value scores on eligible sets

The normalized value is truncated outside its support to give a globally
bounded measurable score. Centering has variance no greater than the
eligible probability, so the total information is controlled by the
expected eligible count.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Classical
namespace ProphetSecretary.Probability

noncomputable def eligibleValue (H : ℝ) (E : Set ℝ) (x : ℝ) : ℝ :=
  E.indicator (fun y => min 1 (max 0 (y/H))) x

lemma eligibleValue_mem_unit (H : ℝ) (E : Set ℝ) (x : ℝ) : eligibleValue H E x∈Icc (0:ℝ) 1 := by
  by_cases hx : x∈E
  · simp only [eligibleValue,Set.indicator_of_mem hx,Set.mem_Icc]
    exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · simp only [eligibleValue,Set.indicator_of_notMem hx,Set.mem_Icc]
    exact ⟨le_rfl,zero_le_one⟩

lemma measurable_eligibleValue (H : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (eligibleValue H E) :=
  (measurable_const.min (measurable_const.max (measurable_id.div_const H))).indicator hE

lemma eligibleValue_eq_on_support {H x : ℝ} (hH : 0<H) (E : Set ℝ) (hx : x∈Icc (0:ℝ) H) :
    eligibleValue H E x=(if x∈E then x/H else 0) := by
  by_cases he : x∈E
  · simp only [eligibleValue,Set.indicator_of_mem he,if_pos he]
    rw [max_eq_right (div_nonneg hx.1 hH.le),min_eq_right ((div_le_one hH).mpr hx.2)]
  · simp only [eligibleValue,Set.indicator_of_notMem he,if_neg he]

noncomputable def eligibleValueScore (μ : Measure ℝ) (H : ℝ) (E : Set ℝ) (x : ℝ) : ℝ :=
  (∫ y,eligibleValue H E y ∂μ)-eligibleValue H E x

lemma measurable_eligibleValueScore (μ : Measure ℝ) (H : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (eligibleValueScore μ H E) := measurable_const.sub (measurable_eligibleValue H hE)

lemma eligibleValueScore_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] (H : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) : (∫ x,eligibleValueScore μ H E x ∂μ)=0 := by
  unfold eligibleValueScore
  rw [integral_sub (integrable_const _) (integrable_of_range μ (measurable_eligibleValue H hE) (eligibleValue_mem_unit H E)),
    integral_const,probReal_univ,one_smul,sub_self]

lemma eligibleValueScore_abs_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (H : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) (x : ℝ) : |eligibleValueScore μ H E x|≤1 := by
  have hm := integral_mem_range μ (measurable_eligibleValue H hE) (eligibleValue_mem_unit H E)
  have hx := eligibleValue_mem_unit H E x
  apply abs_le.mpr
  unfold eligibleValueScore
  constructor <;> linarith only [hm.1,hm.2,hx.1,hx.2]

/-- The centered score spends no more information than the eligible mass. -/
theorem eligibleValueScore_secondMoment_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (H : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (∫ x,(eligibleValueScore μ H E x)^2 ∂μ)≤μ.real E := by
  let y := eligibleValue H E
  have hm : Measurable y := measurable_eligibleValue H hE
  have hy : ∀ x,y x∈Icc (0:ℝ) 1 := eligibleValue_mem_unit H E
  have hLp : MemLp y 2 μ := memLp_of_bounded (Eventually.of_forall hy) hm.aestronglyMeasurable 2
  have he : (∫ x,(eligibleValueScore μ H E x)^2 ∂μ)=Var[y;μ] := by
    rw [variance_eq_integral hm.aemeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp only [eligibleValueScore,y]; ring)
  rw [he,variance_eq_sub hLp]
  change (∫ x,(y x)^2 ∂μ)-(∫ x,y x ∂μ)^2≤_
  have hI := hLp.integrable_sq
  have hInd : Integrable (E.indicator (fun _ : ℝ => (1:ℝ))) μ := (integrable_const _).indicator hE
  have hBound : ∀ x,(y x)^2≤E.indicator (fun _ : ℝ => (1:ℝ)) x := by
    intro x
    by_cases hx : x∈E
    · rw [Set.indicator_of_mem hx]
      nlinarith only [(hy x).1,(hy x).2]
    · simp only [y,eligibleValue,Set.indicator_of_notMem hx,zero_pow (by decide : (2:ℕ)≠0),le_refl]
  have h := integral_mono hI hInd hBound
  have hIndMean : (∫ x,E.indicator (fun _ : ℝ => (1:ℝ)) x ∂μ)=μ.real E := by
    rw [integral_indicator hE,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_one]
  rw [hIndMean] at h
  linarith only [h,sq_nonneg (∫ x,y x ∂μ)]

lemma eligibleValue_monotone {H : ℝ} (hH : 0<H) {E : Set ℝ} (hUpper : IsUpperSet E) :
    Monotone (eligibleValue H E) := by
  intro x z hxz
  by_cases hx : x∈E
  · have hz := hUpper hxz hx
    simp only [eligibleValue,Set.indicator_of_mem hx,Set.indicator_of_mem hz]
    apply min_le_min le_rfl
    exact max_le_max le_rfl (div_le_div_of_nonneg_right hxz hH.le)
  · simp only [eligibleValue,Set.indicator_of_notMem hx]
    exact (eligibleValue_mem_unit H E z).1

lemma eligibleValueScore_antitone (μ : Measure ℝ) {H : ℝ} (hH : 0<H)
    {E : Set ℝ} (hUpper : IsUpperSet E) : Antitone (eligibleValueScore μ H E) := by
  intro x z hxz
  unfold eligibleValueScore
  exact sub_le_sub_left (eligibleValue_monotone hH hUpper hxz) _

lemma eligibleValueScore_shift_strictMono (μ : Measure ℝ) {H h : ℝ} (hH : 0<H) (hh : 0≤h)
    {E : Set ℝ} (hUpper : IsUpperSet E) :
    StrictMono (fun x => x-h*eligibleValueScore μ H E x) := by
  intro x z hxz
  have h := mul_le_mul_of_nonneg_left (eligibleValueScore_antitone μ hH hUpper hxz.le) hh
  linarith only [hxz,h]

/-- On positive displayed values, applying the shift to a threshold
preserves its accept/reject comparison, including equality. -/
lemma positivePart_threshold_comparison {f : ℝ → ℝ} (hf : StrictMono f) {x t : ℝ}
    (hx : 0<max 0 (f x)) : (max 0 (f t)≤max 0 (f x) ↔ t≤x) := by
  have hx' : 0<f x := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
  rw [max_eq_right hx'.le]
  constructor
  · intro h
    exact hf.le_iff_le.mp ((le_max_right _ _).trans h)
  · intro h
    exact max_le hx'.le (hf.monotone h)

end ProphetSecretary.Probability
