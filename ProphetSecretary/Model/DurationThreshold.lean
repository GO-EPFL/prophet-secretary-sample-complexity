import ProphetSecretary.Model.Continuation
import ProphetSecretary.Model.CappedThresholdFamily

/-!
# Duration coefficients and optional threshold caps

A cap is represented by an optional real number: `none` means there is
no finite cap. Threshold comparisons retain the same design instance
when the rule is evaluated under a different product law.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Instance.cappedValueThreshold (Q : Instance n) (cap : Option ℝ)
    (w c : ℝ) (A : Finset (Fin n)) (t : ℝ) (i : Fin n) : ℝ :=
  cap.elim (Q.valueThreshold w c A t i) (fun h => min (Q.valueThreshold w c A t i) h)

noncomputable def Instance.cappedValueRule (Q : Instance n) (cap : Option ℝ)
    (w c : ℝ) : Policy Unit n :=
  thresholdPolicy (fun _ A t i => Q.cappedValueThreshold cap w c A t i)

lemma Instance.cappedValueThreshold_mono_of_continuation (Q : Instance n) (cap : Option ℝ)
    {w c c' s t : ℝ} {A B : Finset (Fin n)} {i : Fin n}
    (h : Q.valueThreshold w c A s i≤Q.valueThreshold w c' B t i) :
    Q.cappedValueThreshold cap w c A s i≤Q.cappedValueThreshold cap w c' B t i := by
  cases cap with
  | none => exact h
  | some H => exact min_le_min_right _ h

lemma Instance.cappedValueThreshold_mono_duration (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ)
    {w c c' : ℝ} (hw : 0<w) (hc : 0≤c) (hcc : c≤c')
    (A : Finset (Fin n)) (t : ℝ) (i : Fin n) :
    Q.cappedValueThreshold cap w c A t i≤Q.cappedValueThreshold cap w c' A t i := by
  apply Q.cappedValueThreshold_mono_of_continuation cap
  apply div_le_div_of_nonneg_right _ hw.le
  exact optimalScalarValue_mono _ (Q.restrictTo_integrable_maximum _ hQ) hw.le
    (mul_nonneg hc (le_max_left _ _)) le_rfl (mul_le_mul_of_nonneg_right hcc (le_max_left _ _))

lemma Instance.cappedValueThreshold_time_coefficient_comparison (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ)
    {w c c' s t : ℝ} (hw : 0<w) (hc : 0≤c) (hc' : 0≤c')
    {A B : Finset (Fin n)} (hAB : A⊆B)
    (hScale : c'*max 0 (1-t)≤c*max 0 (1-s)) (i : Fin n) :
    Q.cappedValueThreshold cap w c' A t i≤Q.cappedValueThreshold cap w c B s i := by
  apply Q.cappedValueThreshold_mono_of_continuation cap
  apply div_le_div_of_nonneg_right _ hw.le
  apply le_trans _ (Q.optimalScalarValue_restrictTo_mono hQ (Finset.erase_subset_erase i hAB)
    hw.le (mul_nonneg hc (le_max_left _ _)))
  exact optimalScalarValue_mono _ (Q.restrictTo_integrable_maximum _ hQ) hw.le
    (mul_nonneg hc' (le_max_left _ _)) le_rfl hScale

lemma Instance.cappedValueThreshold_shift_comparison (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ)
    {w c c' s : ℝ} (hw : 0<w) (hc : 0<c) (hcc : c≤c')
    (hs : 0≤s) (ht : s+(1-c/c')≤1) {A B : Finset (Fin n)} (hAB : A⊆B) (i : Fin n) :
    Q.cappedValueThreshold cap w c' A (s+(1-c/c')) i≤Q.cappedValueThreshold cap w c B s i := by
  have hc' : 0<c' := hc.trans_le hcc
  have hη : 0≤1-c/c' := sub_nonneg.mpr ((div_le_one hc').mpr hcc)
  have hs1 : s≤1 := by linarith only [ht,hη]
  apply Q.cappedValueThreshold_time_coefficient_comparison hQ cap hw hc.le hc'.le hAB
  rw [max_eq_right (sub_nonneg.mpr ht),max_eq_right (sub_nonneg.mpr hs1)]
  have h : c'*(c/c')=c := mul_div_cancel₀ c hc'.ne'
  have hprod : c*s≤c'*s := mul_le_mul_of_nonneg_right hcc hs
  nlinarith only [h,hprod]

lemma Instance.cappedValueRule_stoppingTime_mono_duration (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ)
    {w c c' : ℝ} (hw : 0<w) (hc : 0≤c) (hcc : c≤c')
    (x u : Fin n → ℝ) (D : Finset (Fin n)) :
    (Q.cappedValueRule cap w c).stoppingTime () D x u≤
      (Q.cappedValueRule cap w c').stoppingTime () D x u := by
  apply Policy.stoppingTime_le_of_action_imp
  intro i _ hi
  change Decidable.decide (Q.cappedValueThreshold cap w c _ (u i) i≤x i)=true
  change Decidable.decide (Q.cappedValueThreshold cap w c' _ (u i) i≤x i)=true at hi
  exact decide_eq_true ((Q.cappedValueThreshold_mono_duration hQ cap hw hc hcc _ _ _).trans
    (of_decide_eq_true hi))

lemma Instance.cappedValueRule_isMeasurable (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ)
    {w c : ℝ} (hw : 0≤w) (hc : 0≤c) : (Q.cappedValueRule cap w c).IsMeasurable := by
  classical
  let Ω := Unit × (ℝ × (Fin n × (ℝ × History n)))
  have hH : Measurable (fun z : Ω => unseen z.2.2.2.2) :=
    measurable_unseen.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have ht : Measurable (fun z : Ω => z.2.1) := measurable_fst.comp measurable_snd
  have hi : Measurable (fun z : Ω => z.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hx : Measurable (fun z : Ω => z.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hth := (Q.valueThreshold_jointMeasurable hQ hw hc).comp (hH.prodMk (hi.prodMk ht))
  have h : Measurable (fun z : Ω => Q.cappedValueThreshold cap w c (unseen z.2.2.2.2) z.2.1 z.2.2.1) := by
    cases cap with
    | none => exact hth
    | some H => exact hth.min measurable_const
  apply measurable_to_bool
  change MeasurableSet {z : Ω | Decidable.decide
    (Q.cappedValueThreshold cap w c (unseen z.2.2.2.2) z.2.1 z.2.2.1≤z.2.2.2.1)=true}
  simp only [decide_eq_true_eq]
  exact measurableSet_le h hx

end ProphetSecretary.Model
