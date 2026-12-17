import ProphetSecretary.Model.DisplayedSelectionDuration
import ProphetSecretary.Model.RankScoreSeparation
import ProphetSecretary.Model.ShiftedScoreSelection
import ProphetSecretary.Model.ShiftedScoreStability
import ProphetSecretary.Analysis.DurationResponseStep
import ProphetSecretary.Model.HalfGuarantee

/-!
# Finite duration response near the competitive benchmark

The rank cutoff, mass budget, terminal window, and shift size are fixed from
the cap, benchmark lower bound, and coefficient floor before the instance.
-/
open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Model
open ProphetSecretary.Probability
open MeasureTheory Set

lemma eligibleValue_mean_le_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (H : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (∫ x,eligibleValue H E x ∂μ)≤μ.real E := by
  have hI := integrable_of_range μ (measurable_eligibleValue H hE) (eligibleValue_mem_unit H E)
  have hJ : Integrable (E.indicator (fun _ : ℝ => (1:ℝ))) μ := (integrable_const _).indicator hE
  have h := integral_mono hI hJ (fun x => by
    by_cases hx : x∈E
    · rw [Set.indicator_of_mem hx]
      exact (eligibleValue_mem_unit H E x).2
    · simp only [eligibleValue,Set.indicator_of_notMem hx,le_refl])
  rw [integral_indicator hE,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_one] at h
  exact h

end ProphetSecretary.Model

namespace ProphetSecretary.Model
open ProphetSecretary.Probability

/-- Finite-instance `lem:nonzero`, with constants uniform in the number of
identities and all marginal laws. -/
theorem finite_duration_response_nonzero (H μ α : ℝ) (hH : 0<H) (hμ : 0<μ) (hα : 0<α) :
    ∃ d0 I0 b0 : ℝ,0<d0 ∧ 0<I0 ∧ 0<b0 ∧
      ∀ (n : ℕ) (P : Instance n) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
        (w : ℝ) (hw : w∈Icc α (1-α)),μ≤P.expectedMaximum → normalizedScalarGap P w≤d0 →
        let π := P.valuePolicy (w:=w) (c:=1-w) (P.integrable_maximum_of_bounded hcap)
          (hα.le.trans hw.1) (by linarith only [hα.le,hw.2])
        ∃ g : Fin n → ℝ → ℝ,(∀ i,Measurable (g i)) ∧ (∀ i x,|g i x|≤1) ∧
          (∀ i,(∫ x,g i x ∂P.law i)=0) ∧ information P.law g≤I0 ∧
          b0≤π.expectedDurationScore P g := by
  let R := Real.sqrt 3-1
  have hR : 0<R := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hn := Real.sqrt_nonneg (3:ℝ)
    dsimp only [R]
    nlinarith only [hs,hn]
  have hC : 0<optimalCompetitiveRatio := (by norm_num : (0:ℝ)<1/2).trans_le half_le_optimalCompetitiveRatio
  let g0 := (R-optimalCompetitiveRatio)*min μ 1
  have hg0 : 0<g0 := mul_pos (sub_pos.mpr optimalCompetitiveRatio_lt_sqrt_three_sub_one)
    (lt_min hμ zero_lt_one)
  let b := g0/(8*R)
  let B := 8*R*H/g0
  have hb : 0<b := by dsimp only [b]; positivity
  have hB : 0<B := by dsimp only [B]; positivity
  have hError : b+H*Real.exp (-B)≤g0/(4*R) := by
    have hExp : B≤Real.exp B := by linarith only [Real.add_one_le_exp B]
    have hInv := one_div_le_one_div_of_le hB hExp
    have hTail : H*Real.exp (-B)≤b := by
      rw [Real.exp_neg]
      have hm := mul_le_mul_of_nonneg_left hInv hH.le
      have he : H*(1/B)=b := by dsimp only [B,b]; field_simp
      simpa only [one_div] using hm.trans_eq he
    have he : b+b=g0/(4*R) := by dsimp only [b]; ring
    linarith only [hTail,he]
  let I0 := B+1
  let β := optimalCompetitiveRatio*g0/(4*R*H)
  have hI0 : 0<I0 := by dsimp only [I0]; positivity
  have hβ : 0<β := by dsimp only [β]; positivity
  let s := min (1/2) (β/(4*I0))
  have hs : 0<s := lt_min (by norm_num) (by positivity)
  have hs1 : s≤1 := (min_le_left _ _).trans (by norm_num)
  have hsMass : s*I0≤β/4 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (β/(4*I0))) hI0.le
    have he : (β/(4*I0))*I0=β/4 := by field_simp
    exact h.trans_eq he
  let κ := α*s^2/(4*(H+1))
  have hκ : 0<κ := by dsimp only [κ]; positivity
  let b0 := κ*β/4
  have hb0 : 0<b0 := by dsimp only [b0]; positivity
  let r := b0/(Real.sqrt I0+1)
  have hr : 0<r := by dsimp only [r]; positivity
  let h := min 1 ((α/16)*r^4)
  have hh : 0<h := lt_min zero_lt_one (by positivity)
  have hh1 : h≤1 := min_le_left _ _
  let d0 := min (g0/2) (α*h*β/4)
  have hd0 : 0<d0 := lt_min (by positivity) (by positivity)
  refine ⟨d0,I0,b0,hd0,hI0,hb0,?_⟩
  intro n P hcap w hw hMax hGap
  let c := 1-w
  have hw0 : 0<w := hα.trans_le hw.1
  have hcα : α≤c := by dsimp only [c]; linarith only [hw.2]
  have hc0 : 0<c := hα.trans_le hcα
  have hw1 : w≤1 := hw.2.trans (by linarith only [hα.le])
  have hsum : w+c=1 := by dsimp only [c]; ring
  have hGap0 : normalizedScalarGap P w≤g0/2 := hGap.trans (min_le_left _ _)
  obtain ⟨a,j,_hba,_hjn,hCount,hInfo,hProphet⟩ := P.exists_rankScore_prophet_separation hH hμ hcap hMax
    ⟨hw0.le,hw1⟩ hb.le hB hError hGap0
  let g := P.topRankScore H a j
  let y : Fin n → ℝ → ℝ := fun i => eligibleValue H (upperRankSegment a j i)
  have hg : ∀ i,Measurable (g i) := P.topRankScore_measurable H a j
  have hgb : ∀ i x,|g i x|≤1 := P.topRankScore_bound H a j
  have hgm : ∀ i,(∫ x,g i x ∂P.law i)=0 := P.topRankScore_mean H a j
  have hInfo' : information P.law g≤I0 := hInfo
  have hy : ∀ i,Measurable (y i) := fun i => measurable_eligibleValue H (measurableSet_upperRankSegment a j i)
  have hyB : ∀ i x,y i x∈Icc (0:ℝ) 1 := fun i => eligibleValue_mem_unit H (upperRankSegment a j i)
  have hyM : ∀ i,Monotone (y i) := fun i => eligibleValue_monotone hH (upperRankSegment_upward a j i)
  have hyMass : (∑ i,∫ x,y i x ∂P.law i)≤I0 :=
    (Finset.sum_le_sum (fun i _ => eligibleValue_mean_le_probability (P.law i) H
      (measurableSet_upperRankSegment a j i))).trans hCount
  let d := fun i x => h*g i x
  let hd := fun i => (hg i).const_mul h
  have hdB : ∀ i x,|d i x|≤h := by
    intro i x
    rw [abs_mul,abs_of_pos hh]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgb i x) hh.le
  let f := valueShift d
  have hf : ∀ i,Measurable (f i) := measurable_valueShift d hd
  have hfM : ∀ i,Monotone (f i) := by
    intro i x z hxz
    apply max_le_max le_rfl
    have hAnti := P.topRankScore_antitone hH a j i hxz
    have hm := mul_le_mul_of_nonneg_left hAnti hh.le
    change x-h*g i x≤z-h*g i z
    linarith only [hxz,hm]
  let hn : ∀ i,∀ᵐ x ∂P.law i,0≤f i x := fun _ => Filter.Eventually.of_forall (fun _ => le_max_left _ _)
  let Q := P.mapValues f hf hn
  have hQcap : ∀ i,∀ᵐ x ∂Q.law i,x≤H+1 := by
    intro i
    filter_upwards [P.shifted_bounded hH.le hh.le hcap d hd hdB i] with x hx
    exact hx.trans (by linarith only [hh1])
  let hQ := Q.integrable_maximum_of_bounded hQcap
  let σ := (Q.valuePolicy hQ hw0.le hc0.le).pullbackValuesIndexed f hf
  let π := P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw0.le hc0.le
  have hSel := P.shiftedScore_selection_lower hH.le hh hcap g hg hgb hw0 hc0 hsum
  change -optimalCompetitiveRatio*P.expectedProphetResponse g-normalizedScalarGap P w/(w*h)≤-σ.selectedResponse P g at hSel
  have hSmall : normalizedScalarGap P w/(w*h)≤β/4 := by
    apply (div_le_iff₀ (mul_pos hw0 hh)).mpr
    have hgd := hGap.trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_right hw.1 (by positivity : 0≤h*β/4)
    change normalizedScalarGap P w≤α*h*β/4 at hgd
    nlinarith only [hgd,hm]
  have hA : 3*β/4≤-σ.selectedResponse P g := by
    change β≤-optimalCompetitiveRatio*P.expectedProphetResponse g at hProphet
    linarith only [hSel,hSmall,hProphet]
  have hSD := P.displayed_score_selection_duration f hf hfM hn (by positivity : 0≤H+1) hQcap hw0 hc0 hs hs1 y hy hyB hyM
  change (c*s^2/(2*(c+2*w*(H+1))))*(-σ.selectedResponse P g-s*(∑ i,∫ x,y i x ∂P.law i))≤σ.expectedDurationScore P g at hSD
  have hWaiting : κ≤c*s^2/(2*(c+2*w*(H+1))) :=
    normalized_continuation_floor (by linarith only [hH.le]) hw0 hc0 hcα hsum
  have hRem : β/2≤-σ.selectedResponse P g-s*(∑ i,∫ x,y i x ∂P.law i) := by
    have hm := mul_le_mul_of_nonneg_left hyMass hs.le
    linarith only [hA,hm,hsMass]
  have hDur : κ*β/2≤σ.expectedDurationScore P g := by
    have h₁ := mul_le_mul_of_nonneg_left hRem hκ.le
    have h₂ := mul_le_mul_of_nonneg_right hWaiting ((by positivity : (0:ℝ)≤β/2).trans hRem)
    nlinarith only [hSD,h₁,h₂]
  have hStable := P.shiftedScore_duration_stability hH.le hh.le hcap g hg hgb hgm hw0 hc0
  change |σ.expectedDurationScore P g-π.expectedDurationScore P g|≤
    Real.sqrt (information P.law g)*Real.sqrt (Real.sqrt (16*w*h/c)) at hStable
  have hErrorStep := ProphetSecretary.Analysis.durationResponse_fourthRoot_error (I:=I0) hα hb0 hh.le hw1 hcα
    (show h≤(α/16)*(b0/(Real.sqrt I0+1))^4 from min_le_right _ _)
  have hErrorInfo := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hInfo')
    (Real.sqrt_nonneg (Real.sqrt (16*w*h/c)))
  have hErr : |σ.expectedDurationScore P g-π.expectedDurationScore P g|≤b0 :=
    hStable.trans (hErrorInfo.trans hErrorStep)
  refine ⟨g,hg,hgb,hgm,hInfo',?_⟩
  change b0≤π.expectedDurationScore P g
  have hUpper := (abs_le.mp hErr).2
  dsimp only [b0] at hUpper ⊢
  linarith only [hUpper,hDur]

end ProphetSecretary.Model
