import ProphetSecretary.Model.TopRankSet
import ProphetSecretary.Model.ValueShiftComparison

/-!
# Selection costs for two shift sizes

The smaller shift is used on an upper rank segment and the larger shift
outside it. The comparison accounts for total selection and outside
selection using the same displayed optimum.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def rankShift (E : Fin n → Set ℝ) (a h : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  h*(if x∈E i then a else 1)

lemma measurable_rankShift (E : Fin n → Set ℝ) (hE : ∀ i, MeasurableSet (E i)) (a h : ℝ) (i : Fin n) :
    Measurable (rankShift E a h i) :=
  measurable_const.mul (Measurable.ite (hE i) measurable_const measurable_const)

lemma rankShift_bound (E : Fin n → Set ℝ) {a h : ℝ} (ha : a∈Icc (0 : ℝ) 1) (hh : 0≤h) :
    ∀ i x, |rankShift E a h i x|≤h := by
  intro i x
  unfold rankShift
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg hh ha.1)]
    exact mul_le_of_le_one_right hh ha.2
  · simp only [mul_one,abs_of_nonneg hh,le_refl]

lemma Policy.rankShift_selectedCorrection {Seed : Type*} (π : Policy Seed n)
    (E : Fin n → Set ℝ) (a h : ℝ) (r : Seed) (x u : Fin n → ℝ) :
    π.mappedReward (rankShift E a h) r Finset.univ x u=
      h*(a*π.mappedReward (fun _ _ => 1) r Finset.univ x u+
        (1-a)*π.mappedReward (fun i y => if y∉E i then 1 else 0) r Finset.univ x u) := by
  unfold Policy.mappedReward
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : π.ActualSelects r Finset.univ x u i
  · simp only [if_pos hs,rankShift]
    by_cases he : x i∈E i <;> simp only [he,not_true_eq_false,not_false_eq_true,if_true,if_false] <;> ring
  · simp only [if_neg hs,mul_zero,add_zero]

lemma prophetResponse_rankShift_le (E : Fin n → Set ℝ) {a h : ℝ}
    (ha : 0≤a) (ha1 : a≤1) (hh : 0≤h) (x : Fin n → ℝ) :
    prophetResponse (rankShift E a h) x≤h*(a+(1-a)*
      if ∃ i,ProphetWins x i ∧ x i∉E i then 1 else 0) := by
  by_cases hx : 0<Instance.maximum x
  · obtain ⟨i,hi⟩ := exists_prophetWins hx
    rw [prophetResponse_eq_of_winner _ hi]
    by_cases he : x i∈E i
    · have hn : ¬∃ j,ProphetWins x j ∧ x j∉E j := by
        rintro ⟨j,hj,hn⟩
        exact hn ((prophetWins_unique hj hi).symm ▸ he)
      simp only [rankShift,if_pos he,if_neg hn,mul_zero,add_zero,le_refl]
    · simp only [rankShift,if_neg he,if_pos (show ∃ j,ProphetWins x j ∧ x j∉E j from ⟨i,hi,he⟩)]
      apply le_of_eq
      ring
  · have hz : Instance.maximum x=0 := le_antisymm (not_lt.mp hx) (Instance.maximum_nonnegative x)
    rw [prophetResponse_zero_of_maximum_zero _ hz]
    apply mul_nonneg hh
    apply add_nonneg ha
    apply mul_nonneg (sub_nonneg.mpr ha1)
    split_ifs <;> norm_num

noncomputable def missedWinner (E : Fin n → Set ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ i,ProphetWins x i ∧ x i∉E i}

lemma measurableSet_missedWinner (E : Fin n → Set ℝ) (hE : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (missedWinner E) := by
  unfold missedWinner
  simp only [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_prophetWins i).inter (((hE i).preimage (measurable_pi_apply i)).compl)

lemma RandomizedPolicy.rankShift_selectedCorrection (π : RandomizedPolicy n) (P : Instance n)
    (E : Fin n → Set ℝ) (hE : ∀ i, MeasurableSet (E i)) (a h : ℝ) :
    π.selectedResponse P (rankShift E a h)=h*(a*π.selectedResponse P (fun _ _ => 1)+
      (1-a)*π.selectedResponse P (fun i y => if y∉E i then 1 else 0)) := by
  have hO : ∀ i, Measurable (fun y : ℝ => if y∉E i then (1 : ℝ) else 0) :=
    fun i => Measurable.ite (hE i).compl measurable_const measurable_const
  have hB : ∀ (i : Fin n) (y : ℝ), |if y∉E i then (1 : ℝ) else 0|≤1 := by
    intro i y
    split_ifs <;> norm_num
  have h1 := π.integrable_selectedResponse P (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by norm_num)
  have h2 := π.integrable_selectedResponse P (fun i y => if y∉E i then 1 else 0) hO hB
  unfold RandomizedPolicy.selectedResponse
  simp_rw [Policy.rankShift_selectedCorrection]
  rw [integral_const_mul,integral_add (h1.const_mul a) (h2.const_mul (1-a)),integral_const_mul,integral_const_mul]

lemma Instance.expectedProphetResponse_rankShift_le (P : Instance n)
    (E : Fin n → Set ℝ) (hE : ∀ i, MeasurableSet (E i)) {a h : ℝ}
    (ha : a∈Icc (0 : ℝ) 1) (hh : 0≤h) :
    P.expectedProphetResponse (rankShift E a h)≤h*(a+(1-a)*P.valuesLaw.real (missedWinner E)) := by
  have hm := measurableSet_missedWinner E hE
  have hi : Integrable (fun x : Fin n → ℝ => if x∈missedWinner E then (1 : ℝ) else 0) P.valuesLaw :=
    (integrable_const (1 : ℝ)).indicator hm
  have hR := P.integrable_boundedProphetResponse (rankShift E a h) (measurable_rankShift E hE a h)
    hh (rankShift_bound E ha hh)
  have hc := (integrable_const a).add (hi.const_mul (1-a))
  have hInt := integral_mono hR (hc.const_mul h) (fun x => by
    have hp := prophetResponse_rankShift_le E ha.1 ha.2 hh x
    by_cases hm : ∃ i,ProphetWins x i ∧ x i∉E i
    · have he : x∈missedWinner E := hm
      simpa only [if_pos hm,if_pos he,Pi.add_apply] using hp
    · have he : x∉missedWinner E := hm
      simpa only [if_neg hm,if_neg he,Pi.add_apply] using hp)
  change P.expectedProphetResponse (rankShift E a h)≤∫ x,h*(a+(1-a)*(if x∈missedWinner E then 1 else 0)) ∂P.valuesLaw at hInt
  rw [integral_const_mul,integral_add (integrable_const a) (hi.const_mul (1-a)),integral_const,integral_const_mul] at hInt
  have hInd : (∫ x, if x∈missedWinner E then (1 : ℝ) else 0 ∂P.valuesLaw)=P.valuesLaw.real (missedWinner E) := by
    simpa only [Set.indicator_apply,Pi.one_apply] using integral_indicator_one (μ := P.valuesLaw) hm
  simpa only [probReal_univ,one_smul,hInd] using hInt

/-- The recovered shift controls both total and outside selection for
the same policy, before choosing the numerical constants. -/
theorem Instance.rankShift_selection_comparison (P : Instance n)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x≤1)
    (E : Fin n → Set ℝ) (hE : ∀ i, MeasurableSet (E i))
    {a h w c : ℝ} (ha : a∈Icc (0 : ℝ) 1) (hh : 0<h)
    (hw : 0<w) (hc : 0<c) (hSum : w+c=1) :
    let d := rankShift E a h
    let hd := measurable_rankShift E hE a h
    let Q := P.shifted d hd
    let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded zero_le_one hh.le hcap d hd (rankShift_bound E ha hh.le))
    let π := Q.valuePolicy hQ hw.le hc.le
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    w*h*(a*σ.selectedResponse P (fun _ _ => 1)+
      (1-a)*σ.selectedResponse P (fun i x => if x∉E i then 1 else 0))≤
        normalizedScalarGap P w+optimalCompetitiveRatio*w*h*(a+(1-a)*P.valuesLaw.real (missedWinner E)) := by
  let d := rankShift E a h
  let hd := measurable_rankShift E hE a h
  let Q := P.shifted d hd
  let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded zero_le_one hh.le hcap d hd (rankShift_bound E ha hh.le))
  let π := Q.valuePolicy hQ hw.le hc.le
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  have hC := P.valueShift_comparison zero_le_one hh.le hcap d hd (rankShift_bound E ha hh.le) hw hc hSum
  change w*σ.selectedResponse P d≤_ at hC
  have hR := σ.rankShift_selectedCorrection P E hE a h
  change σ.selectedResponse P d=_ at hR
  rw [hR] at hC
  have hPr := P.expectedProphetResponse_rankShift_le E hE ha hh.le
  have hScale := mul_le_mul_of_nonneg_left hPr (mul_nonneg optimalCompetitiveRatio_nonnegative hw.le)
  calc
    _ = w*(h*(a*σ.selectedResponse P (fun _ _ => 1)+
      (1-a)*σ.selectedResponse P (fun i x => if x∉E i then 1 else 0))) := by ring
    _ ≤ _ := hC
    _ ≤ _ := by nlinarith only [hScale]

end ProphetSecretary.Model
