import ProphetSecretary.Model.ValueShiftComparison

/-!
# Selection response to a centered value shift

Scaling a bounded score by the shift size in the recovered-value
comparison gives the selection term used in `lem:nonzero`.
-/

open MeasureTheory
open scoped BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Policy.mappedReward_const_mul {Seed : Type*} (π : Policy Seed n)
    (g : Fin n → ℝ → ℝ) (h : ℝ) (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) :
    π.mappedReward (fun i a => h*g i a) r D x u=h*π.mappedReward g r D x u := by
  classical
  unfold mappedReward
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma RandomizedPolicy.selectedResponse_const_mul (π : RandomizedPolicy n) (P : Instance n)
    (g : Fin n → ℝ → ℝ) (h : ℝ) :
    π.selectedResponse P (fun i a => h*g i a)=h*π.selectedResponse P g := by
  unfold selectedResponse
  simp_rw [Policy.mappedReward_const_mul]
  exact integral_const_mul _ _

lemma prophetResponse_const_mul (g : Fin n → ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) :
    prophetResponse (fun i a => h*g i a) x=h*prophetResponse g x := by
  classical
  unfold prophetResponse
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma Instance.expectedProphetResponse_const_mul (P : Instance n) (g : Fin n → ℝ → ℝ) (h : ℝ) :
    P.expectedProphetResponse (fun i a => h*g i a)=h*P.expectedProphetResponse g := by
  unfold expectedProphetResponse
  simp_rw [prophetResponse_const_mul]
  exact integral_const_mul _ _

/-- The original scalar gap bounds the response of the actual pulled-back
shifted optimizer; the policy is not reoptimized inside either response. -/
theorem Instance.shiftedScore_selection_lower (P : Instance n) {H h w c : ℝ}
    (hH : 0≤H) (hh : 0<h) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i)) (hb : ∀ i x,|g i x|≤1)
    (hw : 0<w) (hc : 0<c) (hsum : w+c=1) :
    let d := fun i x => h*g i x
    let hd := fun i => (hg i).const_mul h
    let Q := P.shifted d hd
    let hB := fun i x => (abs_mul h (g i x)).trans_le
      (by rw [abs_of_pos hh]; simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb i x) hh.le)
    let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hh.le hcap d hd hB)
    let π := Q.valuePolicy hQ hw.le hc.le
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    (-optimalCompetitiveRatio*P.expectedProphetResponse g-normalizedScalarGap P w/(w*h)≤
      -σ.selectedResponse P g) := by
  let d := fun i x => h*g i x
  let hd := fun i => (hg i).const_mul h
  have hB : ∀ i x,|d i x|≤h := by
    intro i x
    rw [abs_mul,abs_of_pos hh]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb i x) hh.le
  let Q := P.shifted d hd
  let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hh.le hcap d hd hB)
  let π := Q.valuePolicy hQ hw.le hc.le
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  have hComp := P.valueShift_comparison hH hh.le hcap d hd hB hw hc hsum
  change w*σ.selectedResponse P d≤normalizedScalarGap P w+optimalCompetitiveRatio*w*P.expectedProphetResponse d at hComp
  change -optimalCompetitiveRatio*P.expectedProphetResponse g-normalizedScalarGap P w/(w*h)≤-σ.selectedResponse P g
  dsimp only [d] at hComp
  rw [σ.selectedResponse_const_mul,P.expectedProphetResponse_const_mul] at hComp
  have hwh := mul_pos hw hh
  apply (le_of_sub_nonneg ?_)
  have hDiv : σ.selectedResponse P g-optimalCompetitiveRatio*P.expectedProphetResponse g≤normalizedScalarGap P w/(w*h) := by
    apply (le_div_iff₀ hwh).mpr
    nlinarith only [hComp]
  linarith only [hDiv]

end ProphetSecretary.Model
