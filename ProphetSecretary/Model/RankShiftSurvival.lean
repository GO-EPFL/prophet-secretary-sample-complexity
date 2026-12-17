import ProphetSecretary.Model.RankShiftSelection
import ProphetSecretary.Model.ValueTransformSelection
import ProphetSecretary.Analysis.RankSelectionBounds
import ProphetSecretary.Model.SurvivalBound

/-!
# Survival under the two-size rank shift

The recovered-shift comparison bounds total selection and outside
selection. Transporting the constant selection indicator identifies the
same selection probability under the displayed instance.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma RandomizedPolicy.selectedResponse_nonnegative (π : RandomizedPolicy n) (P : Instance n)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i x,0≤g i x) : 0≤π.selectedResponse P g := by
  apply integral_nonneg
  intro ω
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hg i _
  · exact le_rfl

/-- Both selection bounds use the optimizer of the displayed product.
The gap and exceptional prophet mass are the two explicit errors. -/
theorem Instance.rankShift_selection_bounds (P : Instance n)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i,x≤1)
    (E : Fin n → Set ℝ) (hE : ∀ i,MeasurableSet (E i))
    {a h w c : ℝ} (ha : 0<a) (ha2 : a≤1/2) (hh : 0<h)
    (hw : 0<w) (hc : 0<c) (hSum : w+c=1)
    (hMiss : P.valuesLaw.real (missedWinner E)≤a*((1-optimalCompetitiveRatio)/2)/4)
    (hGap : normalizedScalarGap P w/(w*h)≤a*((1-optimalCompetitiveRatio)/2)/4) :
    let d := rankShift E a h
    let hd := measurable_rankShift E hE a h
    let Q := P.shifted d hd
    let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded zero_le_one hh.le hcap d hd
      (rankShift_bound E ⟨ha.le,by linarith only [ha2]⟩ hh.le))
    let π := Q.valuePolicy hQ hw.le hc.le
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    π.selectedResponse Q (fun _ _ => 1)≤optimalCompetitiveRatio+(1-optimalCompetitiveRatio)/4 ∧
      σ.selectedResponse P (fun i x => if x∉E i then 1 else 0)≤4*a := by
  let d := rankShift E a h
  let hd := measurable_rankShift E hE a h
  let Q := P.shifted d hd
  have haMem : a∈Icc (0:ℝ) 1 := ⟨ha.le,by linarith only [ha2]⟩
  let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded zero_le_one hh.le hcap d hd (rankShift_bound E haMem hh.le))
  let π := Q.valuePolicy hQ hw.le hc.le
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  let p := σ.selectedResponse P (fun _ _ => 1)
  let pD := σ.selectedResponse P (fun i x => if x∉E i then 1 else 0)
  let ρ := (1-optimalCompetitiveRatio)/2
  let err := normalizedScalarGap P w/(w*h)
  let e := P.valuesLaw.real (missedWinner E)
  have hC := P.rankShift_selection_comparison hcap E hE haMem hh hw hc hSum
  have wh : 0<w*h := mul_pos hw hh
  have hBudget : a*p+(1-a)*pD≤optimalCompetitiveRatio*(a+(1-a)*e)+err := by
    apply (mul_le_mul_iff_right₀ wh).mp
    have heq : (w*h)*(optimalCompetitiveRatio*(a+(1-a)*e)+err)=
        normalizedScalarGap P w+optimalCompetitiveRatio*w*h*(a+(1-a)*e) := by
      dsimp only [err]
      field_simp
      ring
    rw [heq]
    simpa only [mul_comm] using hC
  have hp : 0≤p := σ.selectedResponse_nonnegative P _ (fun _ _ => zero_le_one)
  have hpD : 0≤pD := σ.selectedResponse_nonnegative P _ (fun _ _ => by split_ifs <;> norm_num)
  have hρ : ρ≤1 := by dsimp [ρ]; linarith only [optimalCompetitiveRatio_nonnegative]
  obtain ⟨hTotal,hOutside⟩ := ProphetSecretary.Analysis.rankSelectionBounds optimalCompetitiveRatio_le_one
    hρ ha ha2 hp hpD measureReal_nonneg hMiss hGap hBudget
  have hLaw := π.selectedResponse_mapValues P (valueShift d) (measurable_valueShift d hd)
    (fun _ => Eventually.of_forall (fun _ => le_max_left _ _)) (fun _ _ => 1) (fun _ => measurable_const)
  change π.selectedResponse Q (fun _ _ => 1)=p at hLaw
  change π.selectedResponse Q (fun _ _ => 1)≤_ ∧ pD≤_
  rw [hLaw]
  exact ⟨by dsimp only [ρ] at hTotal; linarith only [hTotal],hOutside⟩

end ProphetSecretary.Model
