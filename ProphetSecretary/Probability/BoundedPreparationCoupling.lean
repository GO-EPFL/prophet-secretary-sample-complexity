import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Bounded observables under coupled preparation -/

open MeasureTheory Set
namespace ProphetSecretary.Probability

/-- A bounded statistic loses at most the probability that the two prepared
inputs disagree. The observable may include an expectation over fresh randomness. -/
lemma integral_observable_loss_of_ae_agree_off_event {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → A) (ha : Measurable a) (hb : Measurable b)
    (F : A → ℝ) (hF : Measurable F) (hRange : ∀ x,F x∈Icc (0:ℝ) 1)
    (E : Set Ω) (hE : MeasurableSet E) (hAgree : ∀ᵐ x ∂μ,x∉E → a x=b x) :
    (∫ x,F (a x) ∂μ) - μ.real E ≤ ∫ x,F (b x) ∂μ := by
  have hInt (g : Ω → A) (hg : Measurable g) : Integrable (fun x => F (g x)) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (hF.comp hg).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖F (g x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hRange _).1]
      exact (hRange _).2)
  have hIa := hInt a ha
  have hIb := hInt b hb
  have hIE : Integrable (E.indicator (fun _ : Ω => (1:ℝ))) μ :=
    (integrable_const (1:ℝ)).indicator hE
  have hBound : ∀ᵐ x ∂μ,F (a x) ≤ F (b x)+E.indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [hAgree] with x hAgreeX
    by_cases hx : x∈E
    · rw [Set.indicator_of_mem hx]
      linarith [(hRange (a x)).2,(hRange (b x)).1]
    · rw [Set.indicator_of_notMem hx,hAgreeX hx]
      exact le_add_of_nonneg_right (le_refl 0)
  have h := integral_mono_ae hIa (hIb.add hIE) hBound
  change (∫ x,F (a x) ∂μ) ≤ ∫ x,F (b x)+E.indicator (fun _ => (1:ℝ)) x ∂μ at h
  rw [integral_add hIb hIE,integral_indicator_const (1:ℝ) hE,smul_eq_mul,mul_one] at h
  linarith

lemma integral_observable_loss_of_agree_off_event {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → A) (ha : Measurable a) (hb : Measurable b)
    (F : A → ℝ) (hF : Measurable F) (hRange : ∀ x,F x∈Icc (0:ℝ) 1)
    (E : Set Ω) (hE : MeasurableSet E) (hAgree : ∀ x∉E,a x=b x) :
    (∫ x,F (a x) ∂μ) - μ.real E ≤ ∫ x,F (b x) ∂μ :=
  integral_observable_loss_of_ae_agree_off_event μ a b ha hb F hF hRange E hE
    (Filter.Eventually.of_forall hAgree)

end ProphetSecretary.Probability
