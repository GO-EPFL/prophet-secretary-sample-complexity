import ProphetSecretary.Statistics.TrueDesignEmpiricalMoments
import ProphetSecretary.Statistics.EmpiricalSuffixBridge
import ProphetSecretary.Statistics.PrefixComparison

/-!
# Chronological prefixes of fixed-continuation sample errors

A complete offer prefix is a block endpoint of the chronological sample
martingale. The comparison is deterministic and uses any strict arrival order.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics

lemma clock_prefix_eq_ordered_prefix {n : ℕ} (u ξ : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (horder : ProphetSecretary.Model.Instance.HasArrivalOrder u p) (i : Fin n) :
    prefixSum u ξ (some i)=∑ j : Fin n,if j.val<(p.symm i).val+1 then ξ (p j) else 0 := by
  have hmono : StrictMono (fun j : Fin n => u (p j)) := horder
  have he (j : Fin n) : u (p j)≤u i ↔ j.val<(p.symm i).val+1 := by
    have h := (hmono.le_iff_le : u (p j)≤u (p (p.symm i)) ↔ j≤p.symm i)
    simpa only [p.apply_symm_apply,Fin.le_def,Nat.lt_succ_iff] using h
  calc
    _ = ∑ j : Fin n,if u (p j)≤u i then ξ (p j) else 0 := (Equiv.sum_comp p _).symm
    _ = _ := Finset.sum_congr rfl (fun j _ => by simp only [he j])

end ProphetSecretary.Statistics

namespace ProphetSecretary.Model
open ProphetSecretary.Probability ProphetSecretary.Statistics
variable {n k : ℕ}

noncomputable def chronologicalSampleOrder (p : Equiv.Perm (Fin n)) : Fin (n*k)≃Fin n × Fin k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr p (Equiv.refl _))

noncomputable def fixedPremiumRow (P : Instance n) (θ : Fin n → ℝ) (a : (Fin n × Fin k) → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin k,P.empiricalPremiumJump k i (θ i) (a (i,j))

lemma fixedPremiumProcess_block_endpoint (P : Instance n) (p : Equiv.Perm (Fin n))
    (θ : Fin n → ℝ) (a : (Fin n × Fin k) → ℝ) {r : ℕ} (hr : r≤n) :
    fixedPremiumProcess P (chronologicalSampleOrder p) θ (r*k) a=
      ∑ j : Fin n,if j.val<r then fixedPremiumRow P θ a (p j) else 0 := by
  have hrk : r*k≤n*k := Nat.mul_le_mul_right k hr
  let f : Fin r × Fin k → ℝ := fun q => P.empiricalPremiumJump k (p (Fin.castLE hr q.1))
    (θ (p (Fin.castLE hr q.1))) (a (p (Fin.castLE hr q.1),q.2))
  have he (q : Fin (r*k)) : fixedPremiumJump P (chronologicalSampleOrder p) θ q.val a=f (finProdFinEquiv.symm q) := by
    rw [fixedPremiumJump,dif_pos (q.is_lt.trans_le hrk)]
    rfl
  calc
    _ = ∑ j∈Finset.range (r*k),fixedPremiumJump P (chronologicalSampleOrder p) θ j a := by
      simp only [fixedPremiumProcess,Nat.min_eq_left hrk]
    _ = ∑ j : Fin (r*k),fixedPremiumJump P (chronologicalSampleOrder p) θ j.val a :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ j : Fin (r*k),f (finProdFinEquiv.symm j) := Finset.sum_congr rfl (fun j _ => he j)
    _ = ∑ q : Fin r × Fin k,f q := finProdFinEquiv.symm.sum_comp f
    _ = ∑ j : Fin r,fixedPremiumRow P θ a (p (Fin.castLE hr j)) := Fintype.sum_prod_type f
    _ = _ := sum_fin_prefix_castLE hr (fun j => fixedPremiumRow P θ a (p j))

lemma fixedPremium_prefix_le_maximum (P : Instance n) (p : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) (horder : Instance.HasArrivalOrder u p) (θ : Fin n → ℝ) (a : (Fin n × Fin k) → ℝ) :
    prefixEnvelope u (fixedPremiumRow P θ a)≤
      runningMaximum (fun r => |fixedPremiumProcess P (chronologicalSampleOrder p) θ r a|) (n*k) := by
  apply Finset.sup'_le
  intro j _
  cases j with
  | none =>
    change |∑ i,fixedPremiumRow P θ a i|≤_
    have he := fixedPremiumProcess_terminal P (chronologicalSampleOrder p) θ a
    rw [Fintype.sum_prod_type] at he
    change fixedPremiumProcess P (chronologicalSampleOrder p) θ (n*k) a = ∑ i,fixedPremiumRow P θ a i at he
    rw [← he]
    exact le_runningMaximum (fun r => |fixedPremiumProcess P (chronologicalSampleOrder p) θ r a|) (le_refl (n*k))
  | some i =>
    have hr : (p.symm i).val+1≤n := (p.symm i).is_lt
    rw [clock_prefix_eq_ordered_prefix u _ p horder i,← fixedPremiumProcess_block_endpoint P p θ a hr]
    exact le_runningMaximum (fun r => |fixedPremiumProcess P (chronologicalSampleOrder p) θ r a|) (Nat.mul_le_mul_right k hr)

end ProphetSecretary.Model
