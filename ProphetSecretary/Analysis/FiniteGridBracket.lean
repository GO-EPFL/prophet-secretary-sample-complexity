import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# A grid point below a prescribed coefficient

A finite endpoint-preserving grid with bounded adjacent gaps contains a
point below every coefficient in the endpoint interval, within one gap.
-/

open Set
open scoped Classical
namespace ProphetSecretary.Analysis
variable {J : ℕ}

theorem exists_gridPoint_below (z : Fin (J+1) → ℝ) {x ε : ℝ} (hε : 0≤ε)
    (hx : x∈Icc (z 0) (z (Fin.last J)))
    (hGap : ∀ (j : Fin (J+1)) (hj : j.val<J),z ⟨j.val+1,by omega⟩-z j≤ε) :
    ∃ j : Fin (J+1),z j≤x ∧ x-z j≤ε := by
  let A := Finset.univ.filter (fun j => z j≤x)
  have hA : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.1⟩⟩
  let j := A.max' hA
  have hjA := Finset.mem_filter.mp (Finset.max'_mem A hA)
  refine ⟨j,hjA.2,?_⟩
  by_cases hj : j.val<J
  · let k : Fin (J+1) := ⟨j.val+1,by omega⟩
    have hnk : ¬z k≤x := by
      intro hk
      have hkA : k∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      have hkJ := Finset.le_max' A k hkA
      change k.val≤j.val at hkJ
      dsimp [k] at hkJ
      omega
    have hg := hGap j hj
    change z k-z j≤ε at hg
    linarith only [not_le.mp hnk,hg]
  · have hjLast : j=Fin.last J := by apply Fin.ext; have ht := j.isLt; simp only [Fin.val_last]; omega
    rw [hjLast]
    linarith only [hx.2,hε]

end ProphetSecretary.Analysis
