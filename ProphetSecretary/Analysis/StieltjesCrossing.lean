import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic

/-!
# A quantile crossing allowing atoms

For a monotone right-continuous function, a target between two values is
attained across a single possible jump. This supplies a strict-tail and
closed-tail bracket without assuming that the distributions are atomless.
-/

open Filter Set
open scoped Topology
namespace ProphetSecretary.Analysis

theorem exists_stieltjes_crossing (f : StieltjesFunction ℝ) {d H k : ℝ}
    (hd : f d<k) (hH : k≤f H) :
    ∃ a : ℝ, d<a ∧ a≤H ∧ Function.leftLim f a≤k ∧ k≤f a := by
  let S : Set ℝ := {x | k≤f x}
  have hS : S.Nonempty := ⟨H,hH⟩
  have hLower : BddBelow S := ⟨d,fun x hx => by
    apply le_of_lt
    exact lt_of_not_ge (fun h => (not_le_of_gt hd) (hx.trans (f.mono h)))⟩
  let a := sInf S
  have hHa : a≤H := csInf_le hLower hH
  obtain ⟨u,_hu,hlim,hmem⟩ := exists_seq_tendsto_sInf hS hLower
  have hu : ∀ᶠ n in atTop, u n∈Ici a := Eventually.of_forall (fun n => csInf_le hLower (hmem n))
  have hF : Tendsto (fun n => f (u n)) atTop (𝓝 (f a)) :=
    (f.right_continuous a).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,hu⟩)
  have hk : k≤f a := ge_of_tendsto hF (Eventually.of_forall hmem)
  have hda : d<a := by
    by_contra h
    exact (not_le_of_gt hd) (hk.trans (f.mono (not_lt.mp h)))
  have hLeft : Function.leftLim f a≤k := by
    apply le_of_tendsto (f.mono.tendsto_leftLim a)
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply le_of_lt
    by_contra h
    have hxS : x∈S := not_lt.mp h
    exact (not_le_of_gt hx) (csInf_le hLower hxS)
  exact ⟨a,hda,hHa,hLeft,hk⟩

end ProphetSecretary.Analysis
