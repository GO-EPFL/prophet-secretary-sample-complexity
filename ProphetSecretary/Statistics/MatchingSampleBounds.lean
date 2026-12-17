import ProphetSecretary.Model.SampleComplexityMinimum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith

/-!
# Matching hard-budget bounds and sample-complexity asymptotics

A feasible upper budget makes the extended-natural minimum finite and
attained. The lower bound then applies to that minimum itself. Explicit
positive constants precede the right-neighborhood Theta statement.
-/

open Set Filter
open scoped Topology
namespace ProphetSecretary.Statistics
open ProphetSecretary.Model

theorem sampleComplexity_bounds_of_matching_feasible
    (hLower : ∃ a ε0 : ℝ,0<a ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      ∀ k : ℕ,FeasibleBudget ε k → a/ε≤(k:ℝ))
    (hUpper : ∃ A ε1 : ℝ,0<A ∧ 0<ε1 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε1 →
      ∃ k : ℕ,FeasibleBudget ε k ∧ (k:ℝ)≤A/ε) :
    ∃ a A ε0 : ℝ,0<a ∧ 0<A ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      sampleComplexity ε<⊤ ∧ a/ε≤((sampleComplexity ε).toNat:ℝ) ∧
        ((sampleComplexity ε).toNat:ℝ)≤A/ε := by
  obtain ⟨a,εl,ha,hεl,hLow⟩ := hLower
  obtain ⟨A,εu,hA,hεu,hUp⟩ := hUpper
  refine ⟨a,max a A,min εl εu,ha,hA.trans_le (le_max_right _ _),lt_min hεl hεu,?_⟩
  intro ε hε
  obtain ⟨k,hFeasible,hCount⟩ := hUp ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have hNE : ∃ k : ℕ,FeasibleBudget ε k := ⟨k,hFeasible⟩
  have hMin := sampleComplexity_toNat_feasible hNE
  refine ⟨lt_top_iff_ne_top.mpr (sampleComplexity_ne_top hNE),
    hLow ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩ _ hMin,?_⟩
  calc
    _ ≤ (k:ℝ) := by exact_mod_cast sampleComplexity_toNat_le hFeasible
    _ ≤ A/ε := hCount
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hε.1.le

/-- The asymptotic statement follows only after both feasible-budget
bounds have been established, uniformly in the finite instance size. -/
theorem sampleComplexity_theta_of_matching_feasible
    (hLower : ∃ a ε0 : ℝ,0<a ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      ∀ k : ℕ,FeasibleBudget ε k → a/ε≤(k:ℝ))
    (hUpper : ∃ A ε1 : ℝ,0<A ∧ 0<ε1 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε1 →
      ∃ k : ℕ,FeasibleBudget ε k ∧ (k:ℝ)≤A/ε) :
    (fun ε : ℝ => ((sampleComplexity ε).toNat:ℝ))=Θ[𝓝[>] (0:ℝ)] (fun ε => 1/ε) := by
  obtain ⟨a,A,ε0,ha,_hA,hε0,hBound⟩ := sampleComplexity_bounds_of_matching_feasible hLower hUpper
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),ε<ε0 := (gt_mem_nhds hε0).filter_mono nhdsWithin_le_nhds
  have hPositive : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  constructor
  · apply Asymptotics.IsBigO.of_bound A
    filter_upwards [hSmall,hPositive] with ε hNear hPos
    have h := (hBound ε ⟨hPos,hNear⟩).2.2
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sampleComplexity ε).toNat),
      abs_of_pos (inv_pos.mpr hPos),div_eq_mul_inv,one_mul] using h
  · apply Asymptotics.IsBigO.of_bound (1/a)
    filter_upwards [hSmall,hPositive] with ε hNear hPos
    have h := mul_le_mul_of_nonneg_left ((hBound ε ⟨hPos,hNear⟩).2.1) (inv_nonneg.mpr ha.le)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sampleComplexity ε).toNat),
      abs_of_pos (inv_pos.mpr hPos),one_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] using h

end ProphetSecretary.Statistics
