import ProphetSecretary.Statistics.ScalarKeyQuery
import ProphetSecretary.Statistics.ScalarPlannerDataMeasurability

/-! # Joint measurability of the independent-key planner -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

abbrev ScalarKeyMedianInput (n : ℕ) (k : Fin n → ℕ) (r copies : ℕ) :=
  ScalarPlannerDataState n k × (Fin copies → SixSampleTree (IndependentKeySeed n) r)

variable {n : ℕ} {k : Fin n → ℕ}

noncomputable def scalarKeyRecursionWithData (n : ℕ) (k : Fin n → ℕ) :
    MultilevelRecursion (ScalarPlannerDataState n k) (IndependentKeySeed n) (PlannerUniformOutput n) ℝ where
  isEmpty q := (scalarKeyRecursion q.1).isEmpty q.2
  emptyValue q := (scalarKeyRecursion q.1).emptyValue q.2
  offset q := (scalarKeyRecursion q.1).offset q.2
  coefficient _ := 1/4
  sample q := (scalarKeyRecursion q.1).sample q.2
  child q o := (q.1, (scalarKeyRecursion q.1).child q.2 o)
  payoff q := (scalarKeyRecursion q.1).payoff q.2

theorem scalarKeyRecursionWithData_measurable (n : ℕ) (k : Fin n → ℕ) :
    (scalarKeyRecursionWithData n k).IsMeasurable := by
  have hproj : Measurable (fun q : ScalarPlannerDataState n k => (q.1,q.2.1)) := by fun_prop
  have ha := (measurable_plannerActive_data (n := n) (k := k)).comp hproj
  have hcounts : Measurable (fun q : ScalarPlannerDataState n k => scalarPlannerPositiveCounts q.1) :=
    (measurable_scalarPlannerPositiveCounts (n := n) (k := k)).comp measurable_fst
  have hβ := (measurable_scalarPlannerWeight_data (n := n) (k := k)).comp hproj
  have hz := (measurable_scalarPlannerDurationWeight n).comp
    (measurable_snd : Measurable (Prod.snd : ScalarPlannerDataState n k → ScalarPlannerState n))
  have hu := (measurable_scalarPlannerTime n).comp
    (measurable_snd : Measurable (Prod.snd : ScalarPlannerDataState n k → ScalarPlannerState n))
  have hsam : Measurable (fun z : (Finset (Fin n) × ((i : Fin n) → Fin (k i+1))) × IndependentKeySeed n =>
      independentKeyTransition z.1.1 (scalarPlannerCountProbability z.1.2) z.2.1 z.2.2) := by
    apply measurable_from_prod_countable_right
    intro q
    exact measurable_independentKeyTransition q.1 (scalarPlannerCountProbability q.2)
  have hchildSet : Measurable (fun q : ScalarPlannerDataState n k × PlannerUniformOutput n => q.2.2.2) := by
    fun_prop
  have hchildFraction : Measurable (fun q : ScalarPlannerDataState n k × PlannerUniformOutput n => q.2.2.1) := by
    fun_prop
  refine ⟨?_, hz.mul hu, (hz.mul hu).div hβ, measurable_const, ?_, ?_, ?_⟩
  · exact (measurable_of_countable (fun A : Finset (Fin n) => decide (A = ∅))).comp ha
  · simpa only [Function.comp_def, scalarPlannerCountProbability_counts, scalarKeyRecursionWithData,
      scalarKeyRecursion] using hsam.comp (((ha.prodMk hcounts).comp measurable_fst).prodMk measurable_snd)
  · have hrows : Measurable (fun q : ScalarPlannerDataState n k × PlannerUniformOutput n => q.1.1) := by
      fun_prop
    exact hrows.prodMk
      (hchildSet.prodMk (((hu.comp measurable_fst).mul
        (continuous_plannerUnit.measurable.comp hchildFraction)).prodMk (hz.comp measurable_fst)))
  · have hp : Measurable (fun q : (ScalarPlannerDataState n k × PlannerUniformOutput n) × ℝ =>
        ((q.1.1.1,q.1.2),max 0 q.2)) := by fun_prop
    exact (measurable_scalarPlannerPayoff_data (n := n) (k := k)).comp hp

lemma sixSampleEstimate_withData (y : ScalarPlannerRows n k) (r : ℕ) (x : ScalarPlannerState n)
    (t : SixSampleTree (IndependentKeySeed n) r) :
    sixSampleEstimate (scalarKeyRecursionWithData n k) r (y,x) t =
      sixSampleEstimate (scalarKeyRecursion y) r x t := by
  induction t generalizing x with
  | zero => rfl
  | one transition => rfl
  | @step r previous transition upper lower hp hu hl =>
    simp only [scalarKeyRecursionWithData] at hp hu hl
    simp only [sixSampleEstimate,scalarKeyRecursionWithData,hp,hu,hl]

lemma measurable_scalarKeySingle_data_value (r : ℕ) :
    Measurable (fun q : ScalarPlannerDataState n k × SixSampleTree (IndependentKeySeed n) r =>
      (scalarKeySingle q.1.1 q.1.2 r q.2).1) := by
  have hp : Measurable (fun q : ScalarPlannerDataState n k × SixSampleTree (IndependentKeySeed n) r =>
      (q.1.1,q.1.2.1)) := by fun_prop
  have hb := (measurable_scalarPlannerWeight_data (n := n) (k := k)).comp hp
  have he : (fun q : ScalarPlannerDataState n k × SixSampleTree (IndependentKeySeed n) r =>
      sixSampleEstimate (scalarKeyRecursionWithData n k) r q.1 q.2) =
      fun q => sixSampleEstimate (scalarKeyRecursion q.1.1) r q.1.2 q.2 := by
    funext q
    exact sixSampleEstimate_withData q.1.1 r q.1.2 q.2
  have hm := measurable_sixSampleEstimate (scalarKeyRecursionWithData n k)
    (scalarKeyRecursionWithData_measurable n k) r
  rw [he] at hm
  exact hb.mul hm

private lemma measurable_keyConfidenceMedian_data {Data Seed : Type*}
    [MeasurableSpace Data] [MeasurableSpace Seed] (p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (F : Data → Seed → ℝ × ℕ) (hF : Measurable (fun q : Data × Seed => (F q.1 q.2).1)) :
    Measurable (fun q : Data × (Fin (confidenceCopyCount p H) → Seed) =>
      (confidenceMedianCopies p H (F q.1) q.2).value) := by
  simp_rw [confidenceMedianCopies_value]
  apply (measurable_sortedMedian (countedConfidenceLevel p H).1).comp
  apply measurable_pi_iff.mpr
  intro j
  exact hF.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_scalarKeyQueryAtLevel_data (r : ℕ) (p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p) :
    Measurable (fun q : ScalarKeyMedianInput n k r (confidenceCopyCount p H) =>
      (scalarKeyQueryAtLevel q.1.1 q.1.2 r p H q.2).value) := by
  have hm : Measurable (fun q : ScalarKeyMedianInput n k r (confidenceCopyCount p H) =>
      (confidenceMedianCopies p H (scalarKeySingle q.1.1 q.1.2 r) q.2).value) :=
    measurable_keyConfidenceMedian_data p H (fun q : ScalarPlannerDataState n k => scalarKeySingle q.1 q.2 r)
      (measurable_scalarKeySingle_data_value r)
  have hD := scalarKeyRecursionWithData_measurable n k
  have hE : MeasurableSet {q : ScalarKeyMedianInput n k r (confidenceCopyCount p H) |
      (scalarKeyRecursion q.1.1).isEmpty q.1.2 = true} :=
    (hD.isEmpty.comp measurable_fst) (measurableSet_singleton true)
  have hc : Measurable (fun q : ScalarKeyMedianInput n k r (confidenceCopyCount p H) => clipFive
      (confidenceMedianCopies p H (scalarKeySingle q.1.1 q.1.2 r) q.2).value) :=
    measurable_const.max (measurable_const.min hm)
  simp only [scalarKeyQueryAtLevel, apply_ite]
  exact Measurable.ite hE (hD.emptyValue.comp measurable_fst) hc

lemma measurable_scalarKeyClampInput (r copies : ℕ) :
    Measurable (fun q : ScalarKeyMedianInput n k r copies =>
      ((scalarPlannerClampRows q.1.1,q.1.2),q.2)) :=
  (((measurable_scalarPlannerClampRows (n := n) (k := k)).comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd

theorem measurable_scalarKeyQueryAtLevel_clamped_data (r : ℕ) (p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p) :
    Measurable (fun q : ScalarKeyMedianInput n k r (confidenceCopyCount p H) =>
      (scalarKeyQueryAtLevel (scalarPlannerClampRows q.1.1) q.1.2 r p H q.2).value) := by
  let f := fun q : ScalarKeyMedianInput n k r (confidenceCopyCount p H) =>
    (scalarKeyQueryAtLevel q.1.1 q.1.2 r p H q.2).value
  let g := fun q : ScalarKeyMedianInput n k r (confidenceCopyCount p H) =>
    ((scalarPlannerClampRows q.1.1,q.1.2),q.2)
  change Measurable (f ∘ g)
  have hf : Measurable f := measurable_scalarKeyQueryAtLevel_data r p H
  have hg : Measurable g := measurable_scalarKeyClampInput r (confidenceCopyCount p H)
  exact hf.comp hg

end ProphetSecretary.Statistics
