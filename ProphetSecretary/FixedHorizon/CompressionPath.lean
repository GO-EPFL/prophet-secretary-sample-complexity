import ProphetSecretary.FixedHorizon.CompressionMerge
import Mathlib.Algebra.BigOperators.Fin

/-!
# Intermediate product instances for a sequence of group merges

There are n original slots and m new slots. When removing the original
members of group j, leave all the other clocks in place. Then insert the
new variable at slot n+j. Zero slots remain observable throughout.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n m : ℕ}

noncomputable def stage (P : Instance n) (g : Fin n → Fin m) (D E : Finset (Fin m)) :
    Instance (n+m) where
  law := Fin.addCases (fun i => if g i ∈ D then Measure.dirac 0 else P.law i)
    (fun j => if j ∈ E then (compressed P g).law j else Measure.dirac 0)
  probability := by
    intro k
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      split <;> infer_instance
    | right j =>
      rw [Fin.addCases_right]
      split <;> infer_instance
  nonnegative := by
    intro k
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      split
      · simp
      · exact P.nonnegative i
    | right j =>
      rw [Fin.addCases_right]
      split
      · exact (compressed P g).nonnegative j
      · simp

@[simp] lemma stage_left_law (P : Instance n) (g : Fin n → Fin m)
    (D E : Finset (Fin m)) (i : Fin n) :
    (stage P g D E).law (Fin.castAdd m i) = if g i ∈ D then Measure.dirac 0 else P.law i := by
  simp [stage]

@[simp] lemma stage_right_law (P : Instance n) (g : Fin n → Fin m)
    (D E : Finset (Fin m)) (j : Fin m) :
    (stage P g D E).law (Fin.natAdd n j) =
      if j ∈ E then (compressed P g).law j else Measure.dirac 0 := by
  simp [stage]

lemma stage_cap (P : Instance n) (g : Fin n → Fin m) (D E : Finset (Fin m))
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    ∀ k, ∀ᵐ x ∂(stage P g D E).law k, x ≤ 1 := by
  intro k
  induction k using Fin.addCases with
  | left i =>
    rw [stage_left_law]
    split
    · simp
    · exact hcap i
  | right j =>
    rw [stage_right_law]
    split
    · exact compressed_bounded P g zero_le_one hcap j
    · simp

lemma stage_mass (P : Instance n) (g : Fin n → Fin m) (D E : Finset (Fin m))
    (hP : Integrable Instance.maximum P.valuesLaw) :
    (stage P g D E).totalFirstMoment ≤ 2 * P.totalFirstMoment := by
  have hl (i : Fin n) :
      marginalMeans (stage P g D E) (Fin.castAdd m i) ≤ marginalMeans P i := by
    unfold marginalMeans
    rw [stage_left_law]
    split
    · rw [integral_dirac]
      exact marginalMeans_nonneg P i
    · exact le_rfl
  have hr (j : Fin m) :
      marginalMeans (stage P g D E) (Fin.natAdd n j) ≤ marginalMeans (compressed P g) j := by
    unfold marginalMeans
    rw [stage_right_law]
    split
    · exact le_rfl
    · rw [integral_dirac]
      exact marginalMeans_nonneg (compressed P g) j
  change (∑ k, marginalMeans (stage P g D E) k) ≤ _
  rw [Fin.sum_univ_add, two_mul]
  exact add_le_add (Finset.sum_le_sum (fun i _ => hl i))
    ((Finset.sum_le_sum (fun j _ => hr j)).trans (compressed_totalFirstMoment_le P g hP))

lemma stage_empty (P : Instance n) (g : Fin n → Fin m) :
    stage P g ∅ ∅ = P.appendZeros m := by
  apply Instance.eq_of_law_eq
  funext k
  induction k using Fin.addCases <;> simp [Instance.appendZeros]

lemma stage_full_value (P : Instance n) (g : Fin n → Fin m)
    {z : ℝ} (hz : 0 ≤ z)
    (hQ : Integrable Instance.maximum (compressed P g).valuesLaw) :
    optimalScalarValue (stage P g Finset.univ Finset.univ) 1 z =
      optimalScalarValue (compressed P g) 1 z := by
  let e : Fin (n+m) ≃ Fin (m+n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)
  have hl (k : Fin (n+m)) : (stage P g Finset.univ Finset.univ).law k =
      ((compressed P g).appendZeros n).law (e k) := by
    induction k using Fin.addCases with
    | left i =>
      have hi : e (Fin.castAdd m i) = Fin.natAdd m i := by
        simp [e]
      simp [hi, Instance.appendZeros]
    | right j =>
      have hj : e (Fin.natAdd n j) = Fin.castAdd n j := by
        simp [e]
      simp [hj, Instance.appendZeros]
  exact (((compressed P g).appendZeros n).optimalScalarValue_eq_of_law_equiv
    (stage P g Finset.univ Finset.univ) e hl
    ((compressed P g).appendZeros_integrable_maximum n hQ) zero_le_one hz).trans
    ((compressed P g).optimalScalarValue_appendZeros n hQ zero_le_one hz)

def oldSlots (g : Fin n → Fin m) (j : Fin m) : Finset (Fin (n+m)) :=
  (block g j).map (Fin.castAddEmb m)

lemma cast_ne_nat (i : Fin n) (j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro he
  have hv := congrArg Fin.val he
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

lemma mem_oldSlots (g : Fin n → Fin m) (j : Fin m) (i : Fin n) :
    Fin.castAdd m i ∈ oldSlots g j ↔ g i = j := by
  change (Fin.castAddEmb m) i ∈ (block g j).map (Fin.castAddEmb m) ↔ _
  simp [block]

lemma stage_old_zero (P : Instance n) (g : Fin n → Fin m) (D : Finset (Fin m))
    (j : Fin m) :
    ∀ k ∈ oldSlots g j, (stage P g (insert j D) D).law k = Measure.dirac 0 := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
  have hgi := (Finset.mem_filter.mp hi).2
  change (stage _ _ _ _).law (Fin.castAdd m i) = _
  simp [hgi]

lemma stage_outside_equal (P : Instance n) (g : Fin n → Fin m) (D : Finset (Fin m))
    (j : Fin m) :
    ∀ k ∉ oldSlots g j, (stage P g D D).law k = (stage P g (insert j D) D).law k := by
  intro k hk
  induction k using Fin.addCases with
  | left i =>
    have hne : g i ≠ j := fun he => hk ((mem_oldSlots g j i).mpr he)
    simp [hne]
  | right l => simp

lemma stage_load (P : Instance n) (g : Fin n → Fin m) {D : Finset (Fin m)}
    {j : Fin m} (hj : j ∉ D) :
    ∑ k ∈ oldSlots g j, marginalMeans (stage P g D D) k = load (marginalMeans P) g j := by
  rw [oldSlots, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  have hgi := (Finset.mem_filter.mp hi).2
  change marginalMeans _ (Fin.castAdd m i) = _
  simp [marginalMeans,hgi,hj]

lemma stage_adds (P : Instance n) (g : Fin n → Fin m) {D : Finset (Fin m)}
    {j : Fin m} (hj : j ∉ D) (hP : Integrable Instance.maximum P.valuesLaw) :
    AddsOne (stage P g (insert j D) D) (stage P g (insert j D) (insert j D)) (Fin.natAdd n j)
      (∑ k ∈ oldSlots g j, marginalMeans (stage P g D D) k) := by
  constructor
  · simp [hj]
  · intro k hk
    induction k using Fin.addCases with
    | left i => simp
    | right l =>
      have hne : l ≠ j := fun he => hk (by rw [he])
      simp [hne]
  · rw [stage_load P g hj]
    simpa [marginalMeans] using compressed_mean_le P g hP j

lemma stage_premium (P : Instance n) (g : Fin n → Fin m) {D : Finset (Fin m)}
    {j : Fin m} (hj : j ∉ D) (hP : Integrable Instance.maximum P.valuesLaw)
    (v : ℝ) (hv : 0 ≤ v) :
    positivePremium ((stage P g (insert j D) (insert j D)).law (Fin.natAdd n j)) 1 v ≤
      ∑ k ∈ oldSlots g j, positivePremium ((stage P g D D).law k) 1 v := by
  rw [stage_right_law, if_pos (Finset.mem_insert_self _ _), oldSlots, Finset.sum_map]
  apply (compressed_premium_le P g j hP hv).trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  have hgi := (Finset.mem_filter.mp hi).2
  change _ = positivePremium ((stage _ _ _ _).law (Fin.castAdd m i)) _ _
  simp [hgi, hj]

end ProphetSecretary.FixedHorizon
