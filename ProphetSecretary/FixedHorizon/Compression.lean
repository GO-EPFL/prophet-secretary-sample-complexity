import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Partition finitely many variables into a prescribed number of groups.
Process means in decreasing order, assigning each variable to a least
loaded group. A group can exceed twice the average only if it is a singleton.
-/

namespace ProphetSecretary.FixedHorizon

variable {n m : ℕ}

/-- The identities mapped to slot j. Unused slots correspond to dummy zeros. -/
def block (g : Fin n → Fin m) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => g i = j)

/-- Sum of the input means in a slot. -/
noncomputable def load (a : Fin n → ℝ) (g : Fin n → Fin m) (j : Fin m) : ℝ :=
  ∑ i ∈ block g j, a i

lemma load_nonneg {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (g : Fin n → Fin m) (j : Fin m) : 0 ≤ load a g j :=
  Finset.sum_nonneg fun i _ => ha i

lemma sum_load (a : Fin n → ℝ) (g : Fin n → Fin m) :
    ∑ j, load a g j = ∑ i, a i :=
  Finset.sum_fiberwise Finset.univ g a

/-- Group membership and the mean constraint are simultaneous. -/
theorem exists_balanced_groups {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hm : 0 < m) :
    ∃ g : Fin n → Fin m, ∀ j, 1 < (block g j).card →
      load a g j ≤ 2 * (∑ i, a i) / m := by
  let b := (∑ i, a i) / m
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpart (s : Finset (Fin n)) :
      ∃ g : Fin n → Fin m, ∀ j, 1 < (s.filter (fun i => g i = j)).card →
        (∑ i ∈ s with g i = j, a i) ≤ b + b := by
    induction s using Finset.induction_on_min_value a with
    | empty =>
        exact ⟨fun _ => ⟨0, hm⟩, by simp⟩
    | insert i s hi hmin ih =>
        obtain ⟨g, hg⟩ := ih
        have htotal : ∑ j : Fin m, (∑ x ∈ s with g x = j, a x) ≤ ∑ _ : Fin m, b := by
          rw [Finset.sum_fiberwise, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, show (m : ℝ) * b = ∑ i, a i from mul_div_cancel₀ _ hm'.ne']
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun x _ _ => ha x)
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne htotal
        let f := Function.update g i j
        refine ⟨f, fun k hk => ?_⟩
        have hold : s.filter (fun x => f x = k) = s.filter (fun x => g x = k) := by
          ext x
          by_cases hx : x ∈ s
          · have hxi : x ≠ i := by rintro rfl; exact hi hx
            simp [hx, f, hxi]
          · simp [hx]
        have hfi : f i = j := Function.update_self _ _ _
        rw [Finset.filter_insert, hold, hfi] at hk ⊢
        by_cases hjk : j = k
        · subst k
          rw [if_pos rfl] at hk ⊢
          have hx : i ∉ s.filter (fun x => g x = j) := fun h => hi (Finset.mem_filter.mp h).1
          rw [Finset.card_insert_of_notMem hx] at hk
          obtain ⟨x, hxs⟩ := Finset.card_pos.mp (Nat.lt_of_succ_lt_succ hk)
          rw [Finset.sum_insert hx]
          have hai := (hmin x (Finset.mem_filter.mp hxs).1).trans
            (Finset.single_le_sum (fun x _ => ha x) hxs)
          exact add_le_add (hai.trans hj) hj
        · simp only [if_neg hjk] at hk ⊢
          exact hg k hk
  obtain ⟨g, hg⟩ := hpart Finset.univ
  refine ⟨g, fun j hj => (hg j hj).trans_eq ?_⟩
  dsimp only [b]
  ring

/-- A singleton does not change when replaced by its own maximum. -/
noncomputable def mergeCost (a : Fin n → ℝ) (g : Fin n → Fin m) (j : Fin m) : ℝ :=
  if 1 < (block g j).card then (load a g j)^2 else 0

theorem total_mergeCost_le {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hm : 0 < m)
    {g : Fin n → Fin m}
    (hg : ∀ j, 1 < (block g j).card → load a g j ≤ 2 * (∑ i, a i) / m) :
    ∑ j, mergeCost a g j ≤ 2 * (∑ i, a i)^2 / m := by
  have ht : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hb : 0 ≤ 2 * (∑ i, a i) / m :=
    div_nonneg (mul_nonneg (by norm_num) ht) (Nat.cast_pos.mpr hm).le
  calc
    ∑ j, mergeCost a g j ≤ ∑ j, (2 * (∑ i, a i) / m) * load a g j := by
      apply Finset.sum_le_sum
      intro j _
      unfold mergeCost
      split
      · next hj =>
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hg j hj) (load_nonneg ha g j)
      · exact mul_nonneg hb (load_nonneg ha g j)
    _ = 2 * (∑ i, a i)^2 / m := by rw [← Finset.mul_sum, sum_load]; ring

end ProphetSecretary.FixedHorizon
