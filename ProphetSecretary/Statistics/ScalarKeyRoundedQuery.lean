import ProphetSecretary.Statistics.ScalarKeyRoundingBias
import ProphetSecretary.Statistics.ScalarKeyQuery

/-! # Accuracy of the rounded independent-key query -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ}

noncomputable def scalarKeyRoundedSingle (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) (r : ℕ)
    (t : SixSampleTree (IndependentKeySeed n) r) : ℝ × ℕ :=
  (scalarPlannerWeight y x.1*sixSampleEstimate (scalarKeyRoundedRecursion y N hN) r x t,sixSampleTreeWork r t+1)

lemma scalarKeyRoundedSingle_work (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) (r : ℕ) (t : SixSampleTree (IndependentKeySeed n) r) :
    (scalarKeyRoundedSingle y N hN x r t).2≤13^r+1 := Nat.add_le_add_right (sixSampleTreeWork_le r t) 1

lemma measurable_scalarKeyRoundedSingle_value (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) (r : ℕ) :
    Measurable (fun t => (scalarKeyRoundedSingle y N hN x r t).1) :=
  ((measurable_sixSampleEstimate (scalarKeyRoundedRecursion y N hN)
    (scalarKeyRoundedRecursion_measurable y N hN) r).comp
    (measurable_const.prodMk measurable_id)).const_mul (scalarPlannerWeight y x.1)

lemma scalarKeyRoundedSingle_error_identity (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) (r : ℕ) (t : SixSampleTree (IndependentKeySeed n) r) :
    ((scalarKeyRoundedSingle y N hN x r t).1-scalarPlannerWeight y x.1*scalarKeyRoundedValue y N hN x)^2=
      (scalarPlannerWeight y x.1)^2*(sixSampleEstimate (scalarKeyRoundedRecursion y N hN) r x t-scalarKeyRoundedValue y N hN x)^2 := by
  simp only [scalarKeyRoundedSingle]
  ring

lemma integrable_scalarKeyRoundedSingle_sq_error (y : (i : Fin n) → Fin (k i) → ℝ)
    (hcap : ∀ i j,y i j≤1) (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) (r : ℕ) :
    Integrable (fun t => ((scalarKeyRoundedSingle y N hN x r t).1-
      scalarPlannerWeight y x.1*scalarKeyRoundedValue y N hN x)^2)
      (sixSampleTreeLaw (independentKeySeedLaw n) r) := by
  have hm := (memLp_sixSampleEstimate (scalarKeyRoundedRecursion y N hN) (scalarKeyRoundedRecursion_measurable y N hN)
    (fun x _ => scalarKeyRecursion_empty_abs_le y x) (scalarKeyRecursion_offset_abs_le y)
    (fun _ o a => scalarKeyPayoff_bounds y hcap o a) (independentKeySeedLaw n) r x).const_mul (scalarPlannerWeight y x.1)
  exact (hm.sub (memLp_const (scalarPlannerWeight y x.1*scalarKeyRoundedValue y N hN x))).integrable_sq

lemma scalarKeyRoundedSingle_sq_error (y : (i : Fin n) → Fin (k i) → ℝ)
    (hcap : ∀ i j,y i j≤1) (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) (r : ℕ) :
    (∫ t,((scalarKeyRoundedSingle y N hN x r t).1-scalarPlannerWeight y x.1*scalarKeyRoundedValue y N hN x)^2
      ∂sixSampleTreeLaw (independentKeySeedLaw n) r)≤(scalarPlannerWeight y x.1)^2*(1/3:ℝ)^r/16 := by
  simp_rw [scalarKeyRoundedSingle_error_identity]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (scalarKeyRoundedEstimate_sq_error y hcap N hN r x)
    (sq_nonneg (scalarPlannerWeight y x.1))).trans_eq (by ring)

noncomputable def scalarKeyRoundedQuery (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0 < N) (x : ScalarPlannerState n) (r : ℕ) (p : ℝ)
    (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (seed : Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeySeed n) r) : MedianCopiesResult ℝ :=
  if (scalarKeyRecursion y).isEmpty x then
    { value := (scalarKeyRecursion y).emptyValue x, work := 1, copies := 0 }
  else
    let q := confidenceMedianCopies p H (scalarKeyRoundedSingle y N hN x r) seed
    { value := clipFive q.value, work := q.work + 2, copies := q.copies }

variable [∀ i, NeZero (k i)]

theorem scalarKeyRoundedQuery_correct (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j, 0 ≤ y i j) (hcap : ∀ i j, y i j ≤ 1)
    (N : ℕ) (hN : 0 < N) (x : ScalarPlannerState n) (r : ℕ) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hp1 : p < 1) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (hprec : (scalarPlannerWeight y x.1)^2 * (1/3 : ℝ)^r/16 ≤ (h/2)^2 / 64)
    (hgrid : scalarPlannerWeight y x.1*(4+((n:ℝ)+1)^2)/h≤N) :
    let μ := sixSampleTreeLaw (independentKeySeedLaw n) r
    let Q := scalarKeyRoundedQuery y N hN x r p H
    Measurable (fun seed => (Q seed).value) ∧
      (Measure.pi (fun _ : Fin (confidenceCopyCount p H) => μ)).real
        {seed | h < |(Q seed).value - scalarPlannerValue y hy x|} ≤ p ∧
      ∀ seed, (Q seed).copies ≤ confidenceCopyCount p H ∧
        (Q seed).work ≤ confidenceCopyCount p H * (13^r+1) + 10 * (confidenceCopyCount p H+1)^2 + 2 := by
  dsimp only
  let v := scalarPlannerValue y hy x
  let w := scalarPlannerWeight y x.1 * scalarKeyRoundedValue y N hN x
  let μ := sixSampleTreeLaw (independentKeySeedLaw n) r
  have hv := scalarPlannerValue_bounds y hy hcap x
  by_cases hx : (scalarKeyRecursion y).isEmpty x = true
  · have he : (scalarKeyRecursion y).emptyValue x = v := by
      have ha : plannerActive y x.1 = ∅ := of_decide_eq_true hx
      simp [v, scalarPlannerValue, scalarKeyRecursion,scalarPlannerRecursion, ha, Model.Instance.continuationValue_empty]
    simp only [scalarKeyRoundedQuery, hx, if_true, he, v, measurable_const, sub_self, abs_zero,
      not_lt.mpr hh.le, Set.setOf_false, measureReal_empty, hp.le, Nat.zero_le, true_and]
    intro seed
    omega
  · have hβ := scalarPlannerWeight_pos y x.1
    have hvw : |w-v|≤h/3 := by
      rw [abs_sub_comm]
      exact scalarKeyRoundedValue_bias_tolerance y hy hcap N hN x hh hgrid
    have hc := confidenceMedianCopies_correct μ (scalarKeyRoundedSingle y N hN x r)
      (measurable_scalarKeyRoundedSingle_value y N hN x r) w (h/2) p (by positivity) hp hp1 H
      (integrable_scalarKeyRoundedSingle_sq_error y hcap N hN x r)
      ((scalarKeyRoundedSingle_sq_error y hcap N hN x r).trans hprec)
      (13^r+1) (scalarKeyRoundedSingle_work y N hN x r)
    have hClip : Measurable (clipFive (Value := ℝ)) := measurable_const.max (measurable_const.min measurable_id)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [scalarKeyRoundedQuery, if_neg hx, Function.comp_def] using hClip.comp hc.1
    · refine (measureReal_mono ?_).trans hc.2.1
      intro seed hs
      have hs' : h < |clipFive (confidenceMedianCopies p H (scalarKeyRoundedSingle y N hN x r) seed).value - v| := by
        simpa only [Set.mem_setOf_eq, scalarKeyRoundedQuery, if_neg hx, v] using hs
      by_contra! hn
      let a := (confidenceMedianCopies p H (scalarKeyRoundedSingle y N hN x r) seed).value
      have he : |a-v| ≤ |a-w| + |w-v| := by
        calc
          _ = |(a-w)+(w-v)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have htotal := (clipFive_abs_sub_le a hv.1 hv.2).trans he
      have hn' : |a-w| ≤ h/2 := le_of_not_gt hn
      change h < |clipFive a-v| at hs'
      linarith
    · intro seed
      simp only [scalarKeyRoundedQuery, if_neg hx]
      exact ⟨(hc.2.2.2 seed).1.le, Nat.add_le_add_right (hc.2.2.2 seed).2 2⟩

end ProphetSecretary.Statistics
