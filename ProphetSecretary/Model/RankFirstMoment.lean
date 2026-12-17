import ProphetSecretary.Model.RankShiftLateSelection
import ProphetSecretary.Model.RankMomentDecomposition

/-!
# Total first moment from a small scalar gap

The constants depend only on the interior weight margin and the global
competitive ratio. The rank segment limits outside selections; late
selection then absorbs half the total first moment. This proves
`upmom:theorem` at radius proportional to the reciprocal positive count.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace ProphetSecretary.Model

noncomputable def rankFirstMomentSurvival : ℝ := (1-optimalCompetitiveRatio)/2
noncomputable def rankFirstMomentShift (δ : ℝ) : ℝ := δ*rankFirstMomentSurvival^2/64
noncomputable def rankFirstMomentRankMass (δ : ℝ) : ℝ := 4/(rankFirstMomentShift δ*rankFirstMomentSurvival)
noncomputable def rankFirstMomentGapRadius (δ : ℝ) : ℝ := δ*rankFirstMomentShift δ*rankFirstMomentSurvival/4
noncomputable def rankFirstMomentUniformBound (δ : ℝ) : ℝ := 2*rankFirstMomentRankMass δ+7

lemma rankFirstMomentSurvival_pos : 0<rankFirstMomentSurvival := by
  dsimp [rankFirstMomentSurvival]
  linarith only [optimalCompetitiveRatio_le_threeQuarters]

lemma rankFirstMomentSurvival_le_half : rankFirstMomentSurvival≤1/2 := by
  dsimp [rankFirstMomentSurvival]
  linarith only [optimalCompetitiveRatio_nonnegative]

lemma rankFirstMomentShift_pos {δ : ℝ} (hδ : 0<δ) : 0<rankFirstMomentShift δ := by
  unfold rankFirstMomentShift
  exact div_pos (mul_pos hδ (sq_pos_of_pos rankFirstMomentSurvival_pos)) (by norm_num)

lemma rankFirstMomentGapRadius_pos {δ : ℝ} (hδ : 0<δ) : 0<rankFirstMomentGapRadius δ := by
  unfold rankFirstMomentGapRadius
  exact div_pos (mul_pos (mul_pos hδ (rankFirstMomentShift_pos hδ)) rankFirstMomentSurvival_pos) (by norm_num)

lemma rankFirstMomentRankMass_pos {δ : ℝ} (hδ : 0<δ) : 0<rankFirstMomentRankMass δ :=
  div_pos (by norm_num) (mul_pos (rankFirstMomentShift_pos hδ) rankFirstMomentSurvival_pos)

lemma rankFirstMomentRankMass_exp {δ : ℝ} (hδ : 0<δ) :
    Real.exp (-rankFirstMomentRankMass δ)≤rankFirstMomentShift δ*rankFirstMomentSurvival/4 := by
  have hB := rankFirstMomentRankMass_pos hδ
  have he : rankFirstMomentRankMass δ≤Real.exp (rankFirstMomentRankMass δ) :=
    (by linarith only [Real.add_one_le_exp (rankFirstMomentRankMass δ)])
  calc
    _ = 1/Real.exp (rankFirstMomentRankMass δ) := by rw [Real.exp_neg,one_div]
    _ ≤ 1/rankFirstMomentRankMass δ := one_div_le_one_div_of_le hB he
    _ = _ := by unfold rankFirstMomentRankMass; field_simp

/-- Explicit instance-level form of `upmom:theorem`. -/
theorem Instance.totalFirstMoment_le_rank_smallGap {n : ℕ} (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    {δ w c : ℝ} (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hwδ : δ≤w) (hcδ : δ≤c) (hsum : w+c=1)
    (hgap : normalizedScalarGap P w≤rankFirstMomentGapRadius δ/(1+P.positiveCount)) :
    P.totalFirstMoment≤rankFirstMomentUniformBound δ := by
  let ρ := rankFirstMomentSurvival
  let a := rankFirstMomentShift δ
  let B := rankFirstMomentRankMass δ
  let h := 1/(1+P.positiveCount)
  have hρ : 0<ρ := rankFirstMomentSurvival_pos
  have hρ2 : ρ≤1/2 := rankFirstMomentSurvival_le_half
  have ha : 0<a := rankFirstMomentShift_pos hδ
  have ha2 : a≤1/2 := by
    change δ*ρ^2/64≤1/2
    nlinarith only [hδ2,hδ,hρ,hρ2,sq_nonneg (ρ-1/2)]
  have hB : 0<B := rankFirstMomentRankMass_pos hδ
  have hL := P.tailCount_nonnegative 0
  change 0≤P.positiveCount at hL
  have hDen : 0<1+P.positiveCount := by linarith only [hL]
  have hh : 0<h := one_div_pos.mpr hDen
  have hw : 0<w := hδ.trans_le hwδ
  have hc : 0<c := hδ.trans_le hcδ
  have hc1 : c≤1 := by linarith only [hsum,hw]
  have hwh : 0<w*h := mul_pos hw hh
  have hGap : normalizedScalarGap P w/(w*h)≤a*ρ/4 := by
    apply (div_le_iff₀ hwh).mpr
    have hb : normalizedScalarGap P w≤(δ*a*ρ/4)*h := by
      simpa only [h,a,ρ,rankFirstMomentGapRadius,div_eq_mul_inv,mul_one,one_mul] using hgap
    have hm := mul_le_mul_of_nonneg_right hwδ (show 0≤a*ρ*h/4 by positivity)
    nlinarith only [hb,hm]
  obtain ⟨b,j,_hb,_hj,_hSub,hCount,_hLo,hMiss⟩ := P.exists_topRankSet (d := 0) hB
  let E : Fin n → Set ℝ := upperRankSegment b j
  have hE : ∀ i,MeasurableSet (E i) := measurableSet_upperRankSegment b j
  have hMissEq : missedWinner E={x | 0<Instance.maximum x ∧ ∃ i,ProphetWins x i ∧ x i∉E i} := by
    ext x
    constructor
    · rintro ⟨i,hi,hn⟩
      exact ⟨hi.2.1 ▸ hi.1,⟨i,hi,hn⟩⟩
    · exact fun hx => hx.2
  have hMissBound : P.valuesLaw.real (missedWinner E)≤a*ρ/4 := by
    rw [hMissEq]
    exact hMiss.trans (rankFirstMomentRankMass_exp hδ)
  let d := rankShift E a h
  let hd := measurable_rankShift E hE a h
  let Q := P.shifted d hd
  let hQcap := P.shifted_cap hcap d hd (rankShift_nonnegative E ha.le hh.le)
  let hQ := Q.integrable_maximum_of_bounded hQcap
  let π := Q.valuePolicy hQ hw.le hc.le
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  have hbnd := P.rankShift_selection_bounds hcap E hE ha ha2 hh hw hc hsum hMissBound hGap
  change π.selectedResponse Q (fun _ _ => 1)≤optimalCompetitiveRatio+(1-optimalCompetitiveRatio)/4 ∧
    σ.selectedResponse P (fun i x => if x∉E i then 1 else 0)≤4*a at hbnd
  have hNo : ρ≤1-π.selectedResponse Q (fun _ _ => 1) := by
    dsimp only [ρ,rankFirstMomentSurvival]
    linarith only [hbnd.1,optimalCompetitiveRatio_le_one]
  have hSel := σ.outsideTailFirstMoment_selection_bound P hcap E hE (2*h) (8*a/(1+P.totalFirstMoment)) (by
    intro i x _hx hx1 hx2 hxE
    have hl := P.rankShift_selectionAtValue_lower hcap E hE hδ hδ2 hρ.le hρ2 ha.le hh
      hwδ hc.le hc1 (show a=δ*ρ^2/64 from rfl) i hx2 hx1 hxE
    change (ρ≤1-π.selectedResponse Q (fun _ _ => 1)) →
      8*a*x/(1+P.totalFirstMoment)≤σ.rule.selectionProbabilityAtValue P σ.seedLaw i x at hl
    simpa only [div_mul_eq_mul_div] using hl hNo)
  have hS := P.totalFirstMoment_nonnegative
  have hDS : 0<1+P.totalFirstMoment := by linarith only [hS]
  have hTail : P.outsideTailFirstMoment E (2*h)≤(1+P.totalFirstMoment)/2 := by
    have hSel' := hSel.trans hbnd.2
    have hmul := (div_le_iff₀ hDS).mp (by
      simpa only [div_mul_eq_mul_div] using hSel')
    nlinarith only [hmul,ha]
  have hDecomp := P.totalFirstMoment_rank_decomposition hcap E hE (show 0≤2*h by positivity)
  have hsmall : 2*h*P.positiveCount≤2 := by
    calc
      2*h*P.positiveCount=2*P.positiveCount/(1+P.positiveCount) := by dsimp only [h]; ring
      _ ≤ 2 := (div_le_iff₀ hDen).mpr (by linarith only [hL])
  change P.totalFirstMoment≤2*B+7
  change (∑ i,(P.law i).real (E i))≤B+1 at hCount
  linarith only [hDecomp,hsmall,hCount,hTail]

/-- Uniformity includes arbitrary finite size, arbitrary atoms and zero
expected maximum. No policy class is restricted in the scalar gap. -/
theorem bounded_firstMoment_rank_near_critical {δ : ℝ} (hδ : 0<δ) (hδ2 : δ≤1/2) :
    ∃ η S : ℝ,0<η ∧ ∀ (n : ℕ) (P : Instance n) (w c : ℝ),
      (∀ i,∀ᵐ x ∂P.law i,x≤1) → δ≤w → δ≤c → w+c=1 →
      normalizedScalarGap P w≤η/(1+P.positiveCount) → P.totalFirstMoment≤S := by
  refine ⟨rankFirstMomentGapRadius δ,rankFirstMomentUniformBound δ,rankFirstMomentGapRadius_pos hδ,?_⟩
  intro n P w c hcap hw hc hsum hgap
  exact P.totalFirstMoment_le_rank_smallGap hcap hδ hδ2 hw hc hsum hgap

end ProphetSecretary.Model
