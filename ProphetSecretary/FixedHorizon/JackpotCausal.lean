import ProphetSecretary.FixedHorizon.JackpotPolicy

/-! # A simulated decision sees only the past extra clocks -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Model.ZeroSimulation

variable {n N : ℕ}

lemma augmentedHistory_update (H : History n) (z : Fin N → ℝ)
    (j : Fin N) {u x y : ℝ} (hx : u ≤ x) (hy : u ≤ y) :
    augmentedHistory H (Function.update z j x) u =
      augmentedHistory H (Function.update z j y) u := by
  funext k
  induction k using Fin.addCases with
  | left i => simp only [augmentedHistory,Fin.addCases_left]
  | right i =>
    by_cases hi : i = j
    · simp [augmentedHistory,hi,not_lt.mpr hx,not_lt.mpr hy]
    · simp [augmentedHistory,Function.update_of_ne hi]

lemma simulated_action_update (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (v u : Fin n → ℝ) (i : Fin n) (z : Fin N → ℝ) (j : Fin N)
    {x y : ℝ} (hx : u i ≤ x) (hy : u i ≤ y) :
    π.simulateZeros.rule.action (r, Function.update z j x) Finset.univ v u i =
      π.simulateZeros.rule.action (r, Function.update z j y) Finset.univ v u i := by
  let H := history Finset.univ v u (u i)
  let E := fun w : Fin N → ℝ => ∃ k, w k < u i ∧ π.rule.decide r (w k)
    (Fin.natAdd n k) 0 (augmentedHistory H w (w k)) = true
  have he : E (Function.update z j x) ↔ E (Function.update z j y) := by
    unfold E
    apply exists_congr
    intro k
    by_cases hkj : k = j
    · simp [hkj,not_lt.mpr hx,not_lt.mpr hy]
    simp only [Function.update_of_ne hkj]
    by_cases hk : z k < u i
    · rw [augmentedHistory_update H z j (hk.le.trans hx) (hk.le.trans hy)]
    · simp [hk]
  change (π.rule.decide r (u i) (Fin.castAdd N i) (v i)
    (augmentedHistory H (Function.update z j x) (u i)) && decide (¬E (Function.update z j x))) =
    (π.rule.decide r (u i) (Fin.castAdd N i) (v i)
    (augmentedHistory H (Function.update z j y) (u i)) && decide (¬E (Function.update z j y)))
  simp only [augmentedHistory_update H z j hx hy, he]

lemma simulated_reach_update (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (v u : Fin n → ℝ) (i : Fin n) (z : Fin N → ℝ) (j : Fin N)
    {x y : ℝ} (hx : u i ≤ x) (hy : u i ≤ y) :
    π.simulateZeros.rule.Reaches (r, Function.update z j x) v u i ↔
      π.simulateZeros.rule.Reaches (r, Function.update z j y) v u i := by
  unfold Policy.Reaches
  rw [Policy.le_stoppingTime_iff,Policy.le_stoppingTime_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  by_cases hk : u i ≤ u k
  · simp [hk]
  simp only [Policy.mem_accepted, simulated_action_update π r v u k z j
    ((lt_of_not_ge hk).le.trans hx) ((lt_of_not_ge hk).le.trans hy)]

noncomputable def reachedActionGap (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (v u : Fin n → ℝ) (i : Fin n) (b : Bool) (z : Fin N → ℝ) : ℝ :=
  if π.simulateZeros.rule.Reaches (r,z) v u i then
    (if π.simulateZeros.rule.action (r,z) Finset.univ v u i then (1:ℝ) else 0)
      - (if b then (1:ℝ) else 0)
  else 0

theorem reachedActionGap_update (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (v u : Fin n → ℝ) (i : Fin n) (b : Bool) (z : Fin N → ℝ) (j : Fin N)
    {x y : ℝ} (hx : u i ≤ x) (hy : u i ≤ y) :
    reachedActionGap π r v u i b (Function.update z j x) =
      reachedActionGap π r v u i b (Function.update z j y) := by
  unfold reachedActionGap
  simp only [simulated_reach_update π r v u i z j hx hy,
    simulated_action_update π r v u i z j hx hy]

theorem reachedActionGap_measurable (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (v u : Fin n → ℝ) (i : Fin n) (b : Bool) :
    Measurable (reachedActionGap π r v u i b) := by
  let a := π.simulateZeros.rule
  have ha : a.IsMeasurable := π.simulateZeros.measurable_rule
  have hr : Measurable (fun z : Fin N → ℝ => (r,z)) := measurable_const.prodMk measurable_id
  have hE := a.measurableSet_reaches ha (x := fun _ => v) (u := fun _ => u) hr
    (fun _ => measurable_const) (fun _ => measurable_const) i
  have hact := a.measurable_action ha (x := fun _ => v) (u := fun _ => u) hr
    (fun _ => measurable_const) (fun _ => measurable_const) Finset.univ i
  exact Measurable.ite hE ((Measurable.ite (measurableSet_eq_fun hact measurable_const)
    measurable_const measurable_const).sub_const _) measurable_const

lemma reachedActionGap_abs (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (v u : Fin n → ℝ) (i : Fin n) (b : Bool) (z : Fin N → ℝ) :
    |reachedActionGap π r v u i b z| ≤ 1 := by
  unfold reachedActionGap
  split_ifs <;> norm_num

end ProphetSecretary.FixedHorizon
