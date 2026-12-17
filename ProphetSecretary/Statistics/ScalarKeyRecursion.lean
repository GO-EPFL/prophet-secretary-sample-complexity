import ProphetSecretary.Statistics.ScalarPlannerRecursion
import ProphetSecretary.Statistics.IndependentKeyMeasurable

/-!
# The independent-key scalar recursion

The payoff is extended to all real child estimates by taking the positive
part of the threshold. Intermediate estimates themselves are not clipped.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Model

variable {n : ℕ} {k : Fin n → ℕ}

abbrev IndependentKeySeed (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

noncomputable def independentKeySeedLaw (n : ℕ) : Measure (IndependentKeySeed n) :=
  (Instance.clocksLaw n).prod (Instance.clocksLaw n)

instance : IsProbabilityMeasure (independentKeySeedLaw n) := by unfold independentKeySeedLaw; infer_instance

noncomputable def scalarKeyPayoff (y : (i : Fin n) → Fin (k i) → ℝ)
    (o : PlannerUniformOutput n) (a : ℝ) : ℝ := scalarPlannerPayoff y o (max 0 a)

noncomputable def scalarKeyRecursion (y : (i : Fin n) → Fin (k i) → ℝ) :
    MultilevelRecursion (ScalarPlannerState n) (IndependentKeySeed n) (PlannerUniformOutput n) ℝ where
  isEmpty := (scalarPlannerRecursion y).isEmpty
  emptyValue := (scalarPlannerRecursion y).emptyValue
  offset := (scalarPlannerRecursion y).offset
  coefficient _ := 1/4
  sample x s := independentKeyTransition (plannerActive y x.1) (plannerPositiveProbability y) s.1 s.2
  child := (scalarPlannerRecursion y).child
  payoff _ := scalarKeyPayoff y

lemma measurable_scalarKeyPayoff (y : (i : Fin n) → Fin (k i) → ℝ) :
    Measurable (fun q : PlannerUniformOutput n × ℝ => scalarKeyPayoff y q.1 q.2) :=
  (measurable_scalarPlannerPayoff y).comp (measurable_fst.prodMk (measurable_const.max measurable_snd))

lemma scalarKeyRecursion_measurable (y : (i : Fin n) → Fin (k i) → ℝ) :
    (scalarKeyRecursion y).IsMeasurable := by
  have h := scalarPlannerRecursion_measurable y
  have hS : Measurable (fun q : Finset (Fin n) × IndependentKeySeed n =>
      independentKeyTransition (plannerActive y q.1) (plannerPositiveProbability y) q.2.1 q.2.2) := by
    apply measurable_from_prod_countable_right
    intro A
    exact measurable_independentKeyTransition (plannerActive y A) (plannerPositiveProbability y)
  refine ⟨h.isEmpty,h.emptyValue,h.offset,measurable_const,?_,h.child,?_⟩
  · exact hS.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · exact (measurable_scalarKeyPayoff y).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

lemma scalarKeyPayoff_bounds (y : (i : Fin n) → Fin (k i) → ℝ)
    (hcap : ∀ i j, y i j≤1) (o : PlannerUniformOutput n) (a : ℝ) :
    0≤scalarKeyPayoff y o a ∧ scalarKeyPayoff y o a≤1 :=
  scalarPlannerPayoff_bounds y hcap o (le_max_left _ _)

lemma scalarKeyPayoff_lipschitz (y : (i : Fin n) → Fin (k i) → ℝ)
    (o : PlannerUniformOutput n) : LipschitzWith 1 (scalarKeyPayoff y o) := by
  unfold scalarKeyPayoff
  simpa only [one_mul,Function.comp_def,id_eq] using (scalarPlannerPayoff_lipschitz y o).comp (LipschitzWith.id.const_max 0)

lemma scalarKeyRecursion_empty_abs_le (y : (i : Fin n) → Fin (k i) → ℝ)
    (x : ScalarPlannerState n) : |(scalarKeyRecursion y).emptyValue x|≤4 := by
  have hz := scalarPlannerDurationWeight_mem x
  have ht : scalarPlannerTime x∈Icc (0:ℝ) 1 := plannerUnit_mem x.2.1
  change |scalarPlannerDurationWeight x*scalarPlannerTime x|≤4
  rw [abs_of_nonneg (mul_nonneg hz.1 ht.1)]
  exact (mul_le_of_le_one_right hz.1 ht.2).trans hz.2

lemma scalarKeyRecursion_offset_abs_le (y : (i : Fin n) → Fin (k i) → ℝ)
    (x : ScalarPlannerState n) : |(scalarKeyRecursion y).offset x|≤4 := by
  change |scalarPlannerDurationWeight x*scalarPlannerTime x/scalarPlannerWeight y x.1|≤4
  rw [abs_div,abs_of_pos (scalarPlannerWeight_pos y x.1)]
  exact (div_le_self (abs_nonneg _) (scalarPlannerWeight_ge_one y x.1)).trans
    (scalarKeyRecursion_empty_abs_le y x)

variable [∀ i, NeZero (k i)]

lemma scalarKeyPayoff_at_normalizedChild (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1)
    (x : ScalarPlannerState n) (o : PlannerUniformOutput n) :
    (scalarKeyRecursion y).payoff x o
      (scalarPlannerNormalizedValue y hy ((scalarKeyRecursion y).child x o))=
      scalarPlannerReferenceIntegrand y hy x o := by
  change scalarPlannerPayoff y o (max 0 (scalarPlannerNormalizedValue y hy ((scalarPlannerRecursion y).child x o)))=_
  rw [max_eq_right (scalarPlannerNormalizedValue_bounds y hy hcap _).1]
  exact scalarPlannerPayoff_at_normalizedChild y hy x o

end ProphetSecretary.Statistics
