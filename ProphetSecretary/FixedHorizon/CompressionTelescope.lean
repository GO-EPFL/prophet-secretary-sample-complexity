import ProphetSecretary.FixedHorizon.CompressionPath

/-! # Telescoping the scalar cost of the actual group merges -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n m : ℕ}

lemma compressed_empty_group (P : Instance n) (g : Fin n → Fin m) {j : Fin m}
    (hb : block g j = ∅) : (compressed P g).law j = Measure.dirac 0 := by
  have he : blockMaximum g j = fun _ => 0 := by
    funext x
    apply le_antisymm _ (Instance.maximum_nonnegative _)
    apply (blockMaximum_le_iff g j x le_rfl).mpr
    intro i hi
    have hm : i ∈ block g j := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
    rw [hb] at hm
    exact (Finset.notMem_empty i hm).elim
  change P.valuesLaw.map (blockMaximum g j) = _
  rw [he, Measure.map_const, measure_univ, one_smul]

lemma compressed_single_group (P : Instance n) (g : Fin n → Fin m) {i : Fin n} {j : Fin m}
    (hb : block g j = {i}) : (compressed P g).law j = P.law i := by
  have hi : g i = j := (Finset.mem_filter.mp
    (show i ∈ block g j by rw [hb]; simp)).2
  have he : blockMaximum g j =ᵐ[P.valuesLaw] Function.eval i := by
    filter_upwards [P.ae_nonnegative] with x hx
    change blockMaximum g j x = x i
    apply le_antisymm
    · apply (blockMaximum_le_iff g j x (hx i)).mpr
      intro k hk
      have hm : k ∈ block g j := Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩
      rw [hb, Finset.mem_singleton] at hm
      rw [hm]
    · exact (blockMaximum_le_iff g j x (Instance.maximum_nonnegative _)).mp le_rfl _ hi
  exact (Measure.map_congr he).trans (measurePreserving_eval P.law i).map_eq

lemma stage_no_merge (P : Instance n) (g : Fin n → Fin m)
    {D : Finset (Fin m)} {j : Fin m} (hj : j ∉ D)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {z : ℝ} (hz : 0 < z)
    (hsize : (block g j).card ≤ 1) :
    optimalScalarValue (stage P g (insert j D) (insert j D)) 1 z =
      optimalScalarValue (stage P g D D) 1 z := by
  rcases Nat.eq_zero_or_pos (block g j).card with hempty | hnonempty
  · have hb := Finset.card_eq_zero.mp hempty
    have he : stage P g (insert j D) (insert j D) = stage P g D D := by
      apply Instance.eq_of_law_eq
      funext k
      induction k using Fin.addCases with
      | left i =>
        have hne : g i ≠ j := by
          intro he
          have hi : i ∈ block g j := Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩
          simp [hb] at hi
        simp [hne]
      | right k =>
        by_cases hk : k = j
        · subst k
          simp [hj, compressed_empty_group P g hb]
        · simp [hk]
    rw [he]
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (le_antisymm hsize hnonempty)
    have hgi : g i = j := (Finset.mem_filter.mp
      (show i ∈ block g j by rw [hi]; simp)).2
    let e := Equiv.swap (Fin.castAdd m i) (Fin.natAdd n j)
    have hperm (k : Fin (n+m)) : (stage P g (insert j D) (insert j D)).law k =
        (stage P g D D).law (e k) := by
      induction k using Fin.addCases with
      | left k =>
        by_cases hk : k = i
        · subst k
          simp [e,hgi,hj]
        · have hneq : g k ≠ j := by
            intro he
            have hm : k ∈ block g j := Finset.mem_filter.mpr ⟨Finset.mem_univ k,he⟩
            rw [hi, Finset.mem_singleton] at hm
            exact hk hm
          have h1 : Fin.castAdd m k ≠ Fin.castAdd m i := fun h => hk (Fin.castAdd_injective n m h)
          have he : e (Fin.castAdd m k) = Fin.castAdd m k :=
            Equiv.swap_apply_of_ne_of_ne h1 (cast_ne_nat k j)
          simp [he,hneq]
      | right l =>
        by_cases hl : l = j
        · subst l
          simp [e,hgi,hj,compressed_single_group P g hi]
        · have h1 : Fin.natAdd n l ≠ Fin.natAdd n j :=
            fun he => hl (Fin.natAdd_injective m n he)
          have he : e (Fin.natAdd n l) = Fin.natAdd n l :=
            Equiv.swap_apply_of_ne_of_ne (cast_ne_nat i l).symm h1
          simp [he,hl]
    exact (stage P g D D).optimalScalarValue_eq_of_law_equiv _ e hperm
      ((stage P g D D).integrable_maximum_of_bounded (stage_cap P g D D hcap)) zero_le_one hz.le

noncomputable def mergeConstant (S z₀ : ℝ) : ℝ :=
  1/z₀ + (2/z₀^2)*(2*(2*S)/z₀+1)*(2*S)

lemma mergeConstant_nonnegative {S z₀ : ℝ} (hS : 0 ≤ S) (hz₀ : 0 < z₀) :
    0 ≤ mergeConstant S z₀ := by unfold mergeConstant; positivity

theorem stage_value_step (P : Instance n) (g : Fin n → Fin m)
    {D : Finset (Fin m)} {j : Fin m} (hj : j ∉ D)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {S z z₀ : ℝ}
    (hS : P.totalFirstMoment ≤ S) (hz₀ : 0 < z₀) (hzz : z₀ ≤ z) :
    optimalScalarValue (stage P g (insert j D) (insert j D)) 1 z ≤
      optimalScalarValue (stage P g D D) 1 z +
        mergeConstant S z₀ * mergeCost (marginalMeans P) g j := by
  have hz := hz₀.trans_le hzz
  unfold mergeCost
  split
  · let Q := stage P g (insert j D) D
    let R := stage P g (insert j D) (insert j D)
    have hP := P.integrable_maximum_of_bounded hcap
    have hi (B C : Finset (Fin m)) :=
      (stage P g B C).integrable_maximum_of_bounded (stage_cap P g B C hcap)
    have h := one_slot_merge_bound Q (stage P g D D) R (Fin.natAdd n j) (oldSlots g j)
      (hi _ _) (hi _ _) (hi _ _) (stage_old_zero P g D j) (stage_outside_equal P g D j)
      (stage_adds P g hj hP) (stage_premium P g hj hP) hz
    rw [stage_load P g hj] at h
    apply h.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hSn : 0 ≤ S := (show 0 ≤ P.totalFirstMoment from
      Finset.sum_nonneg fun i _ => marginalMeans_nonneg P i).trans hS
    have hq : Q.totalFirstMoment ≤ 2*S :=
      (stage_mass P g _ _ hP).trans (mul_le_mul_of_nonneg_left hS (by norm_num))
    have hr : R.totalFirstMoment ≤ 2*S :=
      (stage_mass P g _ _ hP).trans (mul_le_mul_of_nonneg_left hS (by norm_num))
    have hq0 : 0 ≤ Q.totalFirstMoment := Finset.sum_nonneg fun i _ => marginalMeans_nonneg Q i
    have hr0 : 0 ≤ R.totalFirstMoment := Finset.sum_nonneg fun i _ => marginalMeans_nonneg R i
    have hm1 := one_div_le_one_div_of_le hz₀ hzz
    have hm2 : 2/z^2 ≤ 2/z₀^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hz₀.le hzz 2)
    have hm3 : 2*Q.totalFirstMoment/z ≤ 2*(2*S)/z₀ :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq (by norm_num)) hz₀ hzz
    exact add_le_add hm1 (mul_le_mul (mul_le_mul hm2 (add_le_add hm3 le_rfl)
      (by positivity) (by positivity)) hr hr0 (by positivity))
  · next hsize =>
      rw [stage_no_merge P g hj hcap hz (not_lt.mp hsize), mul_zero, add_zero]

theorem compressed_value_le (P : Instance n) (g : Fin n → Fin m)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {S z z₀ : ℝ}
    (hS : P.totalFirstMoment ≤ S) (hz₀ : 0 < z₀) (hzz : z₀ ≤ z) :
    optimalScalarValue (compressed P g) 1 z ≤ optimalScalarValue P 1 z +
      mergeConstant S z₀ * (∑ j, mergeCost (marginalMeans P) g j) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hQ := (compressed P g).integrable_maximum_of_bounded (compressed_bounded P g zero_le_one hcap)
  have hz := hz₀.trans_le hzz
  have h (D : Finset (Fin m)) :
      optimalScalarValue (stage P g D D) 1 z ≤ optimalScalarValue P 1 z +
        mergeConstant S z₀ * (∑ j ∈ D, mergeCost (marginalMeans P) g j) := by
    induction D using Finset.induction_on with
    | empty =>
      rw [stage_empty, P.optimalScalarValue_appendZeros m hP zero_le_one hz.le,
        Finset.sum_empty, mul_zero, add_zero]
    | insert j D hj ih =>
      apply (stage_value_step P g hj hcap hS hz₀ hzz).trans
      rw [Finset.sum_insert hj, mul_add]
      linarith only [ih]
  rw [← stage_full_value P g hz.le hQ]
  exact h Finset.univ

end ProphetSecretary.FixedHorizon
