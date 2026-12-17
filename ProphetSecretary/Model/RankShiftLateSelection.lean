import ProphetSecretary.Model.RankShiftSurvival
import ProphetSecretary.Model.DownwardShift
import ProphetSecretary.Model.CanonicalSelectionLower

/-!
# Late selection after a two-size downward shift

The late-window estimate is applied to the displayed product, then
transported back at a fixed candidate value. The denominator uses the
original total first moment, since downward shifts can only decrease it.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma rankShift_nonnegative (E : Fin n → Set ℝ) {a h : ℝ}
    (ha : 0≤a) (hh : 0≤h) : ∀ i x,0≤rankShift E a h i x := by
  intro i x
  unfold rankShift
  split_ifs <;> positivity

/-- `upmom:selection`: pointwise selection for an original outside value
at least twice the larger shift. -/
theorem Instance.rankShift_selectionAtValue_lower (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (E : Fin n → Set ℝ) (hE : ∀ i,MeasurableSet (E i))
    {δ ρ a h w c : ℝ} (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hρ : 0≤ρ) (hρ2 : ρ≤1/2) (ha : 0≤a) (hh : 0<h)
    (hwδ : δ≤w) (hc : 0≤c) (hc1 : c≤1)
    (haEq : a=δ*ρ^2/64)
    (i : Fin n) {x : ℝ} (hx : 2*h≤x) (hx1 : x≤1) (hxE : x∉E i) :
    let d := rankShift E a h
    let hd := measurable_rankShift E hE a h
    let Q := P.shifted d hd
    let hQ := Q.integrable_maximum_of_bounded
      (P.shifted_cap hcap d hd (rankShift_nonnegative E ha hh.le))
    let π := Q.valuePolicy hQ (hδ.le.trans hwδ) hc
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    ρ≤1-π.selectedResponse Q (fun _ _ => 1) →
      (8*a)*x/(1+P.totalFirstMoment)≤σ.rule.selectionProbabilityAtValue P σ.seedLaw i x := by
  let d := rankShift E a h
  let hd := measurable_rankShift E hE a h
  let Q := P.shifted d hd
  let hQcap := P.shifted_cap hcap d hd (rankShift_nonnegative E ha hh.le)
  let hQ := Q.integrable_maximum_of_bounded hQcap
  let π := Q.valuePolicy hQ (hδ.le.trans hwδ) hc
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  change (ρ≤1-π.selectedResponse Q (fun _ _ => 1)) →
    (8*a)*x/(1+P.totalFirstMoment)≤σ.rule.selectionProbabilityAtValue P σ.seedLaw i x
  intro hs
  let γ := δ*ρ/2
  have hγ : 0≤γ := by dsimp [γ]; positivity
  have hγρ : γ≤ρ/4 := by dsimp [γ]; nlinarith only [hδ2,hρ]
  have hγ1 : γ≤1 := by linarith only [hγρ,hρ2]
  have hγc : c*γ≤w/2 := by
    have hcγ := mul_le_mul_of_nonneg_right hc1 hγ
    dsimp [γ] at hcγ
    change c*(δ*ρ/2)≤w/2
    nlinarith only [hcγ,hρ2,hδ,hwδ]
  have hy : 0<x-h := by linarith only [hx,hh]
  have hy1 : x-h≤1 := by linarith only [hx1,hh]
  have hSurv : ∀ t∈Icc (0:ℝ) 1, ρ≤(Q.worldLaw (Measure.dirac ())).real
      {ω : World n Unit | t≤π.rule.stoppingTime () Finset.univ ω.1 ω.2.1} := by
    intro t ht
    exact hs.trans (π.survivalProbability_ge_noAcceptance Q ht.2)
  have hl := Q.canonical_selectionAtValue_lower_of_survival hQ (hδ.trans_le hwδ) hc
    hγ hγ1 hγρ hγc hSurv i hy hy1
  have hLaw := π.selectionProbabilityAtValue_mapValues P (valueShift d)
    (measurable_valueShift d hd) (fun _ => Eventually.of_forall (fun _ => le_max_left _ _)) i x
  have hVal : valueShift d i x=x-h := by
    dsimp [valueShift,d,rankShift]
    rw [if_neg hxE,mul_one,max_eq_right hy.le]
  change σ.rule.selectionProbabilityAtValue P σ.seedLaw i x=
    π.rule.selectionProbabilityAtValue Q π.seedLaw i (valueShift d i x) at hLaw
  rw [hVal] at hLaw
  rw [hLaw]
  have hS := P.shifted_totalFirstMoment_le (P.integrable_maximum_of_bounded hcap)
    d hd (rankShift_nonnegative E ha hh.le)
  have hSP := P.totalFirstMoment_nonnegative
  have hSQ := Q.totalFirstMoment_nonnegative
  have hdP : 0<1+P.totalFirstMoment := by linarith only [hSP]
  have hdQ : 0<1+Q.totalFirstMoment := by linarith only [hSQ]
  change Q.totalFirstMoment≤P.totalFirstMoment at hS
  have hcEq : γ*ρ/2=16*a := by dsimp [γ]; rw [haEq]; ring
  rw [hcEq] at hl
  apply le_trans _ hl
  apply (div_le_div_iff₀ hdP hdQ).mpr
  have hx2 : 8*a*x≤16*a*(x-h) := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx)]
  calc
    8*a*x*(1+Q.totalFirstMoment) ≤ (16*a*(x-h))*(1+Q.totalFirstMoment) :=
      mul_le_mul_of_nonneg_right hx2 (by linarith only [hSQ])
    _ ≤ (16*a*(x-h))*(1+P.totalFirstMoment) :=
      mul_le_mul_of_nonneg_left (by linarith only [hS]) (by positivity)

end ProphetSecretary.Model
