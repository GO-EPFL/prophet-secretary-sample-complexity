import ProphetSecretary.Model.Arrival
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform ranks of independent continuous arrival clocks

Every identity has the same rank distribution. The proof counts the
identities below a rank cutoff on each tie-free vector and uses invariance
under identity swaps.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Probability
open ProphetSecretary.Model
variable {N : ℕ}

noncomputable def clockRank (u : Fin N → ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j => u j<u i).card

lemma measurable_clockRank (i : Fin N) : Measurable (fun u => clockRank u i) := by
  have he (u : Fin N → ℝ) : clockRank u i=∑ j : Fin N,if u j<u i then (1:ℕ) else 0 := by
    simp only [clockRank,Finset.sum_boole,Nat.cast_id]
  simp_rw [he]
  exact Finset.measurable_sum _ (fun j _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) measurable_const measurable_const)

lemma clockRank_reindex (u : Fin N → ℝ) (p : Equiv.Perm (Fin N)) (i : Fin N) :
    clockRank (fun j => u (p j)) i=clockRank u (p i) := by
  apply Finset.card_equiv p
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

lemma card_fin_filter_lt {r : ℕ} (hr : r≤N) :
    (Finset.univ.filter (fun j : Fin N => j.val<r)).card=r := by
  calc
    _ = (Finset.range r).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro j hj
        exact ⟨⟨j,(Finset.mem_range.mp hj).trans_le hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_range.mp hj⟩,rfl⟩
    _ = r := Finset.card_range r


lemma clockRank_order (u : Fin N → ℝ) (p : Equiv.Perm (Fin N))
    (hp : Instance.HasArrivalOrder u p) (j : Fin N) : clockRank u (p j)=j.val := by
  have hmono : StrictMono (fun l => u (p l)) := hp
  calc
    _ = (Finset.univ.filter (fun l : Fin N => l.val<j.val)).card := by
      apply Finset.card_equiv p.symm
      intro i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simpa only [p.apply_symm_apply,Fin.lt_def] using (hmono.lt_iff_lt : u (p (p.symm i))<u (p j) ↔ p.symm i<j)
    _ = _ := card_fin_filter_lt j.is_lt.le

lemma sum_clockRank_cutoff {r : ℕ} (hr : r≤N) (u : Fin N → ℝ) (hu : Function.Injective u) :
    (∑ i : Fin N,if clockRank u i<r then (1:ℝ) else 0)=(r:ℝ) := by
  obtain ⟨p,hp⟩ := Instance.exists_arrivalOrder hu
  rw [← Equiv.sum_comp p (fun i => if clockRank u i<r then (1:ℝ) else 0)]
  simp_rw [clockRank_order u p hp]
  simpa only [Finset.sum_boole] using congrArg (fun q : ℕ => (q:ℝ)) (card_fin_filter_lt hr)

/-- Every identity lies among the first `r` clocks with probability `r/N`. -/
theorem integral_clockRank_cutoff (i : Fin N) {r : ℕ} (hr : r≤N) :
    (∫ u,if clockRank u i<r then (1:ℝ) else 0 ∂Instance.clocksLaw N)=(r:ℝ)/(N:ℝ) := by
  let f : Fin N → (Fin N → ℝ) → ℝ := fun i u => if clockRank u i<r then 1 else 0
  have hf (j : Fin N) : Measurable (f j) := Measurable.ite
    (measurableSet_lt (measurable_clockRank j) measurable_const) measurable_const measurable_const
  have hi (j : Fin N) : Integrable (f j) (Instance.clocksLaw N) := Integrable.of_bound (hf j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun u => by dsimp [f]; split_ifs <;> norm_num))
  have hSame (j : Fin N) : (∫ u,f j u ∂Instance.clocksLaw N)=(∫ u,f i u ∂Instance.clocksLaw N) := by
    let p := Equiv.swap i j
    have hp := Instance.clock_reindex_measurePreserving p
    have h := integral_map (μ:=Instance.clocksLaw N) hp.measurable.aemeasurable (hf i).aestronglyMeasurable
    rw [hp.map_eq] at h
    have he (u : Fin N → ℝ) : f i (fun k => u (p k))=f j u := by
      simp only [f,clockRank_reindex,p,Equiv.swap_apply_left]
    simp_rw [he] at h
    exact h.symm
  have hSum : (∑ j : Fin N,∫ u,f j u ∂Instance.clocksLaw N)=(r:ℝ) := by
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    calc
      _ = ∫ _u : Fin N → ℝ,(r:ℝ) ∂Instance.clocksLaw N := integral_congr_ae (by
        filter_upwards [Instance.clocks_pairwise_distinct (n:=N)] with u hu
        exact sum_clockRank_cutoff hr u hu)
      _ = _ := by simp
  simp_rw [hSame] at hSum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  exact (eq_div_iff (by exact_mod_cast (Nat.ne_of_gt (Fin.pos i)) : (N:ℝ)≠0)).mpr (by simpa only [mul_comm] using hSum)

end ProphetSecretary.Probability
