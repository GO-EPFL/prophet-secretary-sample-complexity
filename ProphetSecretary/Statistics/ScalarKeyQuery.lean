import ProphetSecretary.Statistics.ScalarKeyAccuracy

/-! # Confidence amplification of the independent-key scalar estimate -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ}

noncomputable def scalarKeySingle (y : (i : Fin n) → Fin (k i) → ℝ)
    (x : ScalarPlannerState n) (r : ℕ) (t : SixSampleTree (IndependentKeySeed n) r) : ℝ × ℕ :=
  (scalarPlannerWeight y x.1*sixSampleEstimate (scalarKeyRecursion y) r x t,sixSampleTreeWork r t+1)

lemma scalarKeySingle_work (y : (i : Fin n) → Fin (k i) → ℝ)
    (x : ScalarPlannerState n) (r : ℕ) (t : SixSampleTree (IndependentKeySeed n) r) :
    (scalarKeySingle y x r t).2≤13^r+1 := Nat.add_le_add_right (sixSampleTreeWork_le r t) 1

lemma measurable_scalarKeySingle_value (y : (i : Fin n) → Fin (k i) → ℝ)
    (x : ScalarPlannerState n) (r : ℕ) : Measurable (fun t => (scalarKeySingle y x r t).1) :=
  ((measurable_sixSampleEstimate (scalarKeyRecursion y) (scalarKeyRecursion_measurable y) r).comp
    (measurable_const.prodMk measurable_id)).const_mul (scalarPlannerWeight y x.1)

variable [∀ i, NeZero (k i)]

lemma scalarKeySingle_error_identity (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (x : ScalarPlannerState n) (r : ℕ) (t : SixSampleTree (IndependentKeySeed n) r) :
    ((scalarKeySingle y x r t).1-scalarPlannerValue y hy x)^2=
      (scalarPlannerWeight y x.1)^2*(sixSampleEstimate (scalarKeyRecursion y) r x t-scalarPlannerNormalizedValue y hy x)^2 := by
  have he : scalarPlannerWeight y x.1*scalarPlannerNormalizedValue y hy x=scalarPlannerValue y hy x := by
    unfold scalarPlannerNormalizedValue
    field_simp [(scalarPlannerWeight_pos y x.1).ne']
  change (scalarPlannerWeight y x.1*sixSampleEstimate (scalarKeyRecursion y) r x t-scalarPlannerValue y hy x)^2=_
  rw [←he]
  ring

lemma integrable_scalarKeySingle_sq_error (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (x : ScalarPlannerState n) (r : ℕ) :
    Integrable (fun t => ((scalarKeySingle y x r t).1-scalarPlannerValue y hy x)^2)
      (sixSampleTreeLaw (independentKeySeedLaw n) r) := by
  have hm := (memLp_sixSampleEstimate (scalarKeyRecursion y) (scalarKeyRecursion_measurable y)
    (fun x _ => scalarKeyRecursion_empty_abs_le y x) (scalarKeyRecursion_offset_abs_le y)
    (fun _ o a => scalarKeyPayoff_bounds y hcap o a) (independentKeySeedLaw n) r x).const_mul (scalarPlannerWeight y x.1)
  exact (hm.sub (memLp_const (scalarPlannerValue y hy x))).integrable_sq

theorem scalarKeySingle_sq_error (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (x : ScalarPlannerState n) (r : ℕ) :
    (∫ t, ((scalarKeySingle y x r t).1-scalarPlannerValue y hy x)^2
      ∂sixSampleTreeLaw (independentKeySeedLaw n) r)≤(scalarPlannerWeight y x.1)^2*(1/3:ℝ)^r/16 := by
  simp_rw [scalarKeySingle_error_identity y hy x r]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (scalarKeyEstimate_sq_error y hy hcap r x)
    (sq_nonneg (scalarPlannerWeight y x.1))).trans_eq (by ring)

noncomputable def scalarKeyQueryAtLevel (y : (i : Fin n) → Fin (k i) → ℝ)
    (x : ScalarPlannerState n) (r : ℕ) (p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (seed : Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeySeed n) r) :
    MedianCopiesResult ℝ :=
  if (scalarKeyRecursion y).isEmpty x then
    { value := (scalarKeyRecursion y).emptyValue x, work := 1, copies := 0 }
  else
    let q := confidenceMedianCopies p H (scalarKeySingle y x r) seed
    { value := clipFive q.value, work := q.work + 2, copies := q.copies }

/-- A level meeting the explicit squared-error tolerance gives a complete
confidence-amplified query, including the exact empty-state return. -/
theorem scalarKeyQueryAtLevel_correct (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j, 0 ≤ y i j) (hcap : ∀ i j, y i j ≤ 1) (x : ScalarPlannerState n) (r : ℕ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (hp1 : p < 1) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (hprec : (scalarPlannerWeight y x.1)^2 * (1/3 : ℝ)^r/16 ≤ h^2/64) :
    Measurable (fun seed => (scalarKeyQueryAtLevel y x r p H seed).value) ∧
      (Measure.pi (fun _ : Fin (confidenceCopyCount p H) =>
        sixSampleTreeLaw (independentKeySeedLaw n) r)).real
          {seed | h < |(scalarKeyQueryAtLevel y x r p H seed).value - scalarPlannerValue y hy x|} ≤ p ∧
      ∀ seed, (scalarKeyQueryAtLevel y x r p H seed).copies ≤ confidenceCopyCount p H ∧
        (scalarKeyQueryAtLevel y x r p H seed).work ≤
          confidenceCopyCount p H * (13^r + 1) + 10 * (confidenceCopyCount p H + 1)^2 + 2 := by
  let μ := sixSampleTreeLaw (independentKeySeedLaw n) r
  let C := confidenceCopyCount p H
  let ν : Measure (Fin C → SixSampleTree (IndependentKeySeed n) r) := Measure.pi (fun _ => μ)
  by_cases hx : (scalarKeyRecursion y).isEmpty x = true
  · have he : plannerActive y x.1 = ∅ := of_decide_eq_true hx
    have hv : (scalarKeyRecursion y).emptyValue x = scalarPlannerValue y hy x := by
      simp [scalarKeyRecursion,scalarPlannerRecursion, scalarPlannerValue, he, Model.Instance.continuationValue_empty]
    simp only [scalarKeyQueryAtLevel, hx, if_true, hv, measurable_const, sub_self, abs_zero,
      not_lt.mpr hh.le, Set.setOf_false, measureReal_empty, Nat.zero_le, true_and]
    exact ⟨hp.le, fun _ => by omega⟩
  · have hc := confidenceMedianCopies_correct μ (scalarKeySingle y x r)
      (measurable_scalarKeySingle_value y x r) (scalarPlannerValue y hy x) h p hh hp hp1 H
      (integrable_scalarKeySingle_sq_error y hy hcap x r)
      ((scalarKeySingle_sq_error y hy hcap x r).trans hprec)
      (13^r + 1) (scalarKeySingle_work y x r)
    have hv := scalarPlannerValue_bounds y hy hcap x
    have hClip : Measurable (clipFive (Value := ℝ)) := measurable_const.max (measurable_const.min measurable_id)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [scalarKeyQueryAtLevel, if_neg hx, Function.comp_def] using hClip.comp hc.1
    · have hsub : {seed | h < |(scalarKeyQueryAtLevel y x r p H seed).value - scalarPlannerValue y hy x|} ⊆
          {seed | h < |(confidenceMedianCopies p H (scalarKeySingle y x r) seed).value - scalarPlannerValue y hy x|} := by
        intro seed hb
        have hclip := clipFive_abs_sub_le (confidenceMedianCopies p H (scalarKeySingle y x r) seed).value hv.1 hv.2
        simp only [Set.mem_setOf_eq, scalarKeyQueryAtLevel, if_neg hx] at hb
        exact hb.trans_le hclip
      exact (measureReal_mono (μ := ν) hsub (measure_ne_top _ _)).trans hc.2.1
    · intro seed
      obtain ⟨hCopies, hWork⟩ := hc.2.2.2 seed
      simp only [scalarKeyQueryAtLevel, if_neg hx]
      exact ⟨hCopies.le, Nat.add_le_add_right hWork 2⟩

end ProphetSecretary.Statistics
