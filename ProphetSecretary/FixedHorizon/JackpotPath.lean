import ProphetSecretary.Model.Policy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# A pathwise replacement identity for two causal policies

Both action arrays are evaluated on the same complete trajectory.  The
comparator after a decision uses its usual history, including previously
rejected observations. The terminal value is one even on an empty suffix.
-/

open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n : ℕ}

noncomputable def firstAccepted (A : Finset (Fin n)) (u : Fin n → ℝ)
    (a : Fin n → Bool) : ℝ :=
  (insert 1 ((A.filter fun i => a i = true).image u)).min' ⟨1,Finset.mem_insert_self _ _⟩

lemma firstAccepted_le_terminal (A : Finset (Fin n)) (u : Fin n → ℝ)
    (a : Fin n → Bool) : firstAccepted A u a ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

lemma firstAccepted_lower {A : Finset (Fin n)} {u : Fin n → ℝ}
    {a : Fin n → Bool} {x : ℝ} (hx : x ≤ 1)
    (h : ∀ i ∈ A, a i = true → x ≤ u i) : x ≤ firstAccepted A u a := by
  apply Finset.le_min'
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hx
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact h j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2

lemma firstAccepted_step {A : Finset (Fin n)} {u : Fin n → ℝ}
    (a : Fin n → Bool) (i : Fin n) (hi : i ∈ A)
    (hfirst : ∀ j ∈ A, u i ≤ u j) (hu : u i ≤ 1) :
    firstAccepted A u a = if a i then u i else firstAccepted (A.erase i) u a := by
  by_cases h : a i = true
  · rw [if_pos h]
    exact le_antisymm (Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,rfl⟩)))
      (firstAccepted_lower hu (fun j hj _ => hfirst j hj))
  rw [if_neg h]
  have hh : (A.filter fun j => a j = true) = ((A.erase i).filter fun j => a j = true) := by
    ext j
    by_cases hj : j = i
    · simp [hj,h]
    · simp [hj]
  unfold firstAccepted
  simp only [hh]

/-- Time of the first accepted candidate strictly later than i. -/
noncomputable def afterCandidate (A : Finset (Fin n)) (u : Fin n → ℝ)
    (a : Fin n → Bool) (i : Fin n) : ℝ :=
  firstAccepted (A.filter fun j => u i < u j) u a

theorem discrepancy_telescope (A : Finset (Fin n)) (u : Fin n → ℝ)
    (a b : Fin n → Bool) (f : ℝ → ℝ) (hinj : Function.Injective u)
    (hu : ∀ i, u i ≤ 1) :
    f (firstAccepted A u a) - f (firstAccepted A u b) =
      ∑ i ∈ A, if u i ≤ firstAccepted A u a then
        ((if a i then (1:ℝ) else 0) - (if b i then (1:ℝ) else 0)) *
        (f (u i) - f (afterCandidate A u b i)) else 0 := by
  refine Finset.strongInductionOn A ?_
  intro S ih
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [firstAccepted]
  obtain ⟨i,hi,hfirst⟩ := Finset.exists_min_image S u hS
  have hlt (j : Fin n) (hj : j ∈ S.erase i) : u i < u j :=
    lt_of_le_of_ne (hfirst j (Finset.mem_erase.mp hj).2)
      (fun h => (Finset.mem_erase.mp hj).1 (hinj h).symm)
  have hreached : u i ≤ firstAccepted S u a :=
    firstAccepted_lower (hu i) (fun j hj _ => hfirst j hj)
  have hiAfter : afterCandidate S u b i = firstAccepted (S.erase i) u b := by
    have hset : (S.filter fun j => u i < u j) = S.erase i := by
      ext j
      exact ⟨fun h => Finset.mem_erase.mpr
        ⟨fun heq => (ne_of_lt (Finset.mem_filter.mp h).2) (congrArg u heq).symm,
         (Finset.mem_filter.mp h).1⟩,fun h => Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp h).2,hlt j h⟩⟩
    rw [afterCandidate,hset]
  have hjAfter (j : Fin n) (hj : j ∈ S.erase i) :
      afterCandidate S u b j = afterCandidate (S.erase i) u b j := by
    have hset : (S.filter fun k => u j < u k) = ((S.erase i).filter fun k => u j < u k) := by
      ext k
      by_cases hk : k = i
      · simp [hk,not_lt.mpr (hlt j hj).le]
      · simp [hk]
    rw [afterCandidate,afterCandidate,hset]
  rw [← Finset.add_sum_erase S _ hi, if_pos hreached, hiAfter]
  let tail := fun j => if u j ≤ firstAccepted S u a then
    ((if a j then (1:ℝ) else 0) - (if b j then (1:ℝ) else 0)) *
        (f (u j) - f (afterCandidate S u b j)) else 0
  have hstepA := firstAccepted_step a i hi hfirst (hu i)
  have hstepB := firstAccepted_step b i hi hfirst (hu i)
  by_cases ha : a i = true
  · rw [if_pos ha] at hstepA
    have hzero : (∑ j ∈ S.erase i, tail j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [tail,hstepA,if_neg (not_le_of_gt (hlt j hj))]
    rw [hzero, hstepA, hstepB, if_pos ha]
    split <;> ring
  · rw [if_neg ha] at hstepA
    have heq : (∑ j ∈ S.erase i, tail j) =
        f (firstAccepted (S.erase i) u a) - f (firstAccepted (S.erase i) u b) := by
      rw [ih (S.erase i) (Finset.erase_ssubset hi)]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [tail,hstepA,hjAfter j hj]
    rw [heq,hstepA,hstepB,if_neg ha]
    split <;> ring

/-- The preceding finite telescope specialized to the actual actions, reach
events, and stopping times of two history-dependent policies. -/
theorem policy_discrepancy_telescope {Seed Base : Type*}
    (π : Policy Seed n) (π₀ : Policy Base n) (r : Seed) (r₀ : Base)
    (x u : Fin n → ℝ) (f : ℝ → ℝ) (hinj : Function.Injective u) (hu : ∀ i, u i ≤ 1) :
    f (π.stoppingTime r Finset.univ x u) - f (π₀.stoppingTime r₀ Finset.univ x u) =
      ∑ i, if π.Reaches r x u i then
        ((if π.action r Finset.univ x u i then (1:ℝ) else 0) -
         (if π₀.action r₀ Finset.univ x u i then (1:ℝ) else 0)) *
        (f (u i) - f (afterCandidate Finset.univ u (π₀.action r₀ Finset.univ x u) i)) else 0 :=
  discrepancy_telescope Finset.univ u (π.action r Finset.univ x u)
    (π₀.action r₀ Finset.univ x u) f hinj hu

end ProphetSecretary.FixedHorizon
