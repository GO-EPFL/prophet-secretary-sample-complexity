import ProphetSecretary.Statistics.ScalarKeyFixedPoint
import ProphetSecretary.Statistics.IndependentKeyOperatorError
import ProphetSecretary.Statistics.PlannerRoundedOperator
import ProphetSecretary.Analysis.FiniteRankValue
import ProphetSecretary.Analysis.SixSampleAccuracy

/-! # The rounded independent-key fixed point -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ} {k : Fin n → ℕ}

noncomputable def scalarKeyRoundedRecursion (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0<N) :
    MultilevelRecursion (ScalarPlannerState n) (IndependentKeySeed n) (PlannerUniformOutput n) ℝ :=
  {scalarKeyRecursion y with sample := fun x s =>
    independentKeyRoundedTransition (plannerActive y x.1) (plannerPositiveProbability y) N hN s}

lemma scalarKeyRoundedRecursion_measurable (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0<N) : (scalarKeyRoundedRecursion y N hN).IsMeasurable := by
  have h := scalarKeyRecursion_measurable y
  exact ⟨h.isEmpty,h.emptyValue,h.offset,h.coefficient,
    h.sample.comp (measurable_fst.prodMk ((measurable_independentKeyRoundSeed N hN).comp measurable_snd)),h.child,h.payoff⟩

lemma scalarKeyRoundedRecursion_rank (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) (hx : (scalarKeyRoundedRecursion y N hN).isEmpty x=false)
    (s : IndependentKeySeed n) :
    (plannerActive y ((scalarKeyRoundedRecursion y N hN).child x
      ((scalarKeyRoundedRecursion y N hN).sample x s)).1).card<(plannerActive y x.1).card := by
  have hA : (plannerActive y x.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_false hx)
  exact lt_of_le_of_lt (Finset.card_le_card (plannerActive_subset y _))
    (independentKeyTransition_child_card_lt _ _ _ _ hA)

lemma scalarKeyRecursion_empty_bounds (y : (i : Fin n) → Fin (k i) → ℝ) (x : ScalarPlannerState n) :
    0≤(scalarKeyRecursion y).emptyValue x ∧ (scalarKeyRecursion y).emptyValue x≤4 :=
  ⟨mul_nonneg (scalarPlannerDurationWeight_mem x).1 (plannerUnit_mem x.2.1).1,
    (le_abs_self _).trans (scalarKeyRecursion_empty_abs_le y x)⟩

lemma scalarKeyRecursion_offset_bounds (y : (i : Fin n) → Fin (k i) → ℝ) (x : ScalarPlannerState n) :
    0≤(scalarKeyRecursion y).offset x ∧ (scalarKeyRecursion y).offset x≤4 :=
  ⟨div_nonneg (scalarKeyRecursion_empty_bounds y x).1 (scalarPlannerWeight_pos y x.1).le,
    (le_abs_self _).trans (scalarKeyRecursion_offset_abs_le y x)⟩

lemma scalarKeyRecursion_coefficient_bounds (y : (i : Fin n) → Fin (k i) → ℝ) (x : ScalarPlannerState n) :
    0≤(scalarKeyRecursion y).coefficient x ∧ (scalarKeyRecursion y).coefficient x≤1/4 := by
  change (0:ℝ)≤1/4 ∧ (1/4:ℝ)≤1/4
  norm_num

noncomputable def scalarKeyRoundedValue (y : (i : Fin n) → Fin (k i) → ℝ) (N : ℕ) (hN : 0<N) :
    ScalarPlannerState n → ℝ := finiteRankValue (scalarKeyRoundedRecursion y N hN) (independentKeySeedLaw n) (n+1)

lemma measurable_scalarKeyRoundedValue (y : (i : Fin n) → Fin (k i) → ℝ) (N : ℕ) (hN : 0<N) :
    Measurable (scalarKeyRoundedValue y N hN) :=
  measurable_finiteRankValue _ (scalarKeyRoundedRecursion_measurable y N hN) _ _

lemma scalarKeyRoundedValue_bounds (y : (i : Fin n) → Fin (k i) → ℝ) (hcap : ∀ i j,y i j≤1)
    (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) :
    0≤scalarKeyRoundedValue y N hN x ∧ scalarKeyRoundedValue y N hN x≤5 :=
  finiteRankValue_bounds _ (scalarKeyRoundedRecursion_measurable y N hN) _
    (fun x _ => ⟨(scalarKeyRecursion_empty_bounds y x).1,(scalarKeyRecursion_empty_bounds y x).2.trans (by norm_num)⟩)
    (scalarKeyRecursion_offset_bounds y) (scalarKeyRecursion_coefficient_bounds y)
    (fun _ o a _ _ => scalarKeyPayoff_bounds y hcap o a) _ x

lemma scalarKeyRoundedValue_fixed (y : (i : Fin n) → Fin (k i) → ℝ) (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) :
    scalarKeyRoundedValue y N hN x=finiteRankStep (scalarKeyRoundedRecursion y N hN)
      (independentKeySeedLaw n) (scalarKeyRoundedValue y N hN) x := by
  apply finiteRankValue_fixed _ _ (fun x => (plannerActive y x.1).card) (scalarKeyRoundedRecursion_rank y N hN)
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

lemma scalarKeyRoundedValue_empty (y : (i : Fin n) → Fin (k i) → ℝ) (N : ℕ) (hN : 0<N)
    (x : ScalarPlannerState n) (hx : (scalarKeyRoundedRecursion y N hN).isEmpty x=true) :
    (scalarKeyRoundedRecursion y N hN).emptyValue x=scalarKeyRoundedValue y N hN x := by
  rw [scalarKeyRoundedValue_fixed y N hN x,finiteRankStep,if_pos hx]

lemma scalarKeyRoundedEstimate_sq_error (y : (i : Fin n) → Fin (k i) → ℝ) (hcap : ∀ i j,y i j≤1)
    (N : ℕ) (hN : 0<N) (r : ℕ) (x : ScalarPlannerState n) :
    (∫ t,(sixSampleEstimate (scalarKeyRoundedRecursion y N hN) r x t-scalarKeyRoundedValue y N hN x)^2
      ∂sixSampleTreeLaw (independentKeySeedLaw n) r)≤(1/3:ℝ)^r/16 := by
  apply integral_sixSampleEstimate_sq_error_le _ (scalarKeyRoundedRecursion_measurable y N hN)
    (fun x _ => scalarKeyRecursion_empty_abs_le y x) (scalarKeyRecursion_offset_abs_le y)
    (fun _ o a => scalarKeyPayoff_bounds y hcap o a) (fun _ o => scalarKeyPayoff_lipschitz y o)
    (scalarKeyRoundedValue y N hN) (measurable_scalarKeyRoundedValue y N hN)
    (fun x => abs_le.mpr ⟨by linarith [(scalarKeyRoundedValue_bounds y hcap N hN x).1],
      (scalarKeyRoundedValue_bounds y hcap N hN x).2⟩)
    (scalarKeyRoundedValue_empty y N hN) (independentKeySeedLaw n)
  intro x hx
  have hc : (scalarKeyRoundedRecursion y N hN).coefficient x=(1/4:ℝ) := rfl
  simpa only [finiteRankStep,hx,Bool.false_eq_true,if_false,hc] using scalarKeyRoundedValue_fixed y N hN x

end ProphetSecretary.Statistics
