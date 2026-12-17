import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# Cutting a finite ordered list of atoms at a prescribed mass

An atom has mass at most one. Adding atoms in rank order until a level
is reached overshoots that level by at most one.
-/

open scoped BigOperators
namespace ProphetSecretary.Analysis

def rankMass {n : ℕ} (p : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i, if i.val<j then p i else 0

lemma rankMass_zero {n : ℕ} (p : Fin n → ℝ) : rankMass p 0=0 := by simp [rankMass]

lemma rankMass_full {n : ℕ} (p : Fin n → ℝ) : rankMass p n=∑ i,p i := by
  simp only [rankMass,Fin.is_lt,if_true]

lemma rankMass_mono {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i,0≤p i) : Monotone (rankMass p) := by
  intro j k hjk
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val<j
  · simp only [hi,hi.trans_le hjk,if_true,le_refl]
  · simp only [hi,if_false]
    split_ifs
    · exact hp i
    · exact le_rfl

lemma rankMass_succ {n : ℕ} (p : Fin n → ℝ) (j : ℕ) :
    rankMass p (j+1)=rankMass p j+(if hj : j<n then p ⟨j,hj⟩ else 0) := by
  have h : rankMass p (j+1)-rankMass p j=∑ i : Fin n,if i.val=j then p i else 0 := by
    unfold rankMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val=j
    · simp [hi]
    · by_cases hij : i.val<j
      · simp [hi,hij,show i.val<j+1 by omega]
      · simp [hi,hij,show ¬i.val<j+1 by omega]
  by_cases hj : j<n
  · rw [dif_pos hj]
    have hs : (∑ i : Fin n, if i.val=j then p i else 0)=p ⟨j,hj⟩ := by
      rw [Finset.sum_eq_single ⟨j,hj⟩]
      · simp
      · intro i _ hne
        exact if_neg (fun e => hne (Fin.ext e))
      · simp
    rw [hs] at h
    linarith only [h]
  · rw [dif_neg hj]
    have hs : (∑ i : Fin n, if i.val=j then p i else 0)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by have := i.isLt; omega)
    rw [hs] at h
    linarith only [h]

/-- The initial strict tail has mass at most the target. Completing it
with whole ordered atoms achieves the target with overshoot at most one. -/
theorem exists_rankMass_cut {n : ℕ} (p : Fin n → ℝ)
    (hp1 : ∀ i,p i≤1) {base target : ℝ} (hb : base≤target)
    (ht : target≤base+∑ i,p i) :
    ∃ j : ℕ, j≤n ∧ target≤base+rankMass p j ∧ base+rankMass p j≤target+1 := by
  have hex : ∃ j : ℕ, target≤base+rankMass p j := ⟨n,by rw [rankMass_full]; exact ht⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hjn : j≤n := Nat.find_min' hex (by rw [rankMass_full]; exact ht)
  refine ⟨j,hjn,hj,?_⟩
  by_cases hz : j=0
  · rw [hz,rankMass_zero,add_zero]
    linarith only [hb]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hPrev : ¬target≤base+rankMass p k := Nat.find_min hex (by dsimp only [j] at hk ⊢; omega)
    have hkn : k<n := by omega
    change base+rankMass p j≤_
    rw [hk,rankMass_succ,dif_pos hkn]
    linarith only [hPrev,hp1 ⟨k,hkn⟩]

end ProphetSecretary.Analysis
