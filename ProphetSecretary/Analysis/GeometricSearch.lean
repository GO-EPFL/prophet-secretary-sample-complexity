import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-! # A counted geometric precision search -/

namespace ProphetSecretary.Analysis

private lemma geometricSearch_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q p : K) (hq : q∈Set.Icc (0:K) 1) (H : ∃ n : ℕ, q^n≤p)
    (n : ℕ) (a : K) (ha : a=q^n) (hStop : ¬a≤p) : n<Nat.find H := by
  by_contra h
  have he := pow_right_anti₀ hq.1 hq.2 (Nat.le_of_not_gt h)
  exact hStop (ha.trans_le (he.trans (Nat.find_spec H)))

def countedGeometricSearch {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q p : K) (hq : q∈Set.Icc (0:K) 1) (H : ∃ n : ℕ, q^n≤p)
    (n : ℕ) (a : K) (ha : a=q^n) : ℕ × ℕ :=
  if hStop : a≤p then (n,1) else
    let r := countedGeometricSearch q p hq H (n+1) (a*q) (by rw [ha,pow_succ])
    (r.1,r.2+3)
termination_by Nat.find H-n
decreasing_by
  have h := geometricSearch_lt q p hq H n a ha hStop
  omega

lemma countedGeometricSearch_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q p : K) (hq : q∈Set.Icc (0:K) 1) (H : ∃ n : ℕ, q^n≤p)
    (n : ℕ) (a : K) (ha : a=q^n) (hn : n≤Nat.find H) :
    (countedGeometricSearch q p hq H n a ha).1=Nat.find H ∧
    (countedGeometricSearch q p hq H n a ha).2=3*(Nat.find H-n)+1 := by
  rw [countedGeometricSearch]
  split_ifs with hStop
  · have hi := Nat.find_min' H (by rwa [←ha])
    constructor <;> dsimp only <;> omega
  · have h := geometricSearch_lt q p hq H n a ha hStop
    have ih := countedGeometricSearch_spec q p hq H (n+1) (a*q) (by rw [ha,pow_succ]) (by omega)
    constructor
    · exact ih.1
    · dsimp only
      omega
termination_by Nat.find H-n
decreasing_by omega

def countedGeometricLevel {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q p : K) (hq : q∈Set.Icc (0:K) 1) (H : ∃ n : ℕ, q^n≤p) : ℕ × ℕ :=
  countedGeometricSearch q p hq H 0 1 (by simp)

lemma countedGeometricLevel_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q p : K) (hq : q∈Set.Icc (0:K) 1) (H : ∃ n : ℕ, q^n≤p) :
    (countedGeometricLevel q p hq H).1=Nat.find H ∧
    (countedGeometricLevel q p hq H).2=3*Nat.find H+1 := by
  simpa only [countedGeometricLevel,Nat.sub_zero] using countedGeometricSearch_spec q p hq H 0 1 (by simp) (Nat.zero_le _)

end ProphetSecretary.Analysis
