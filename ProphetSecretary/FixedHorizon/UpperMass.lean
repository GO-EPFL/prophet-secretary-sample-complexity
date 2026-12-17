import ProphetSecretary.FixedHorizon.UpperInitial

/-!
# Small initial mass from a nearby optimal duration

The time coefficient is lowered by δ before shifting values, so eligible
observations are always taken. A small scalar gap at the lower coefficient
and a lower estimate on the shifted optimizer's mean duration then give
an explicit upper bound on the total eligible probability.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

lemma shifted_gap_upper (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {h z : ℝ} (hh : 0 ≤ h) (hb : ∀ i, h ≤ b i) (hz : 0 ≤ z) :
    scalarGap (shiftedRows P b h hb) 1 z ≤ scalarGap P 1 z + h := by
  let Q := shiftedRows P b h hb
  have hQ := shift_integrable P hP hh hb
  have hval := Q.optimalScalarValue_mono_stopLoss P hQ hP (shift_order P hP hh hb)
    zero_lt_one hz
  have hmax := shifted_prophet P hP hh hb
  have hu := (eligibilityInstance P b).expectedMaximum_le_of_bounded zero_le_one
    (eligible_bound P b)
  have hcost : optimalCompetitiveRatio * (P.expectedMaximum - Q.expectedMaximum) ≤ h := by
    have hdiff : P.expectedMaximum - Q.expectedMaximum ≤ h := by
      linarith only [hmax, mul_le_mul_of_nonneg_left hu hh]
    exact (mul_le_mul_of_nonneg_left hdiff optimalCompetitiveRatio_nonnegative).trans
      (mul_le_of_le_one_left hh optimalCompetitiveRatio_le_one)
  change scalarGap Q 1 z ≤ _
  unfold scalarGap
  linarith only [hval,hcost]

/-- A dimension-independent quantitative bound on the initial upper
segment. The only analytic input about duration is at the shifted optimizer. -/
theorem mass_of_duration_floor (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z δ h r B : ℝ}
    (hδ : 0 < δ) (hsmall : δ < z) (hh : 0 < h) (hz : h ≤ z/2)
    (hdrop : 2*h*(2*P.totalFirstMoment + (z-δ)) ≤ δ*(z-δ))
    (hr : 0 < r) (hr1 : r ≤ 1) (hB : P.totalFirstMoment / (z/2) ≤ B)
    (hrB : 2*r*(B+2) ≤ 16)
    (hgap : scalarGap P 1 (z-δ)/h ≤ r^3/128)
    (hdur :
      let b := upperCut P z h
      let hb := upperCut_ge P hP (hδ.le.trans hsmall.le) hz
      let Q := shiftedRows P b h hb
      let π := Q.valuePolicy (shift_integrable P hP hh.le hb) zero_le_one (sub_nonneg.mpr hsmall.le)
      optimalCompetitiveRatio - r^2/128 ≤ π.expectedDuration Q) :
    totalMass P (upperCut P z h) ≤ 2*r := by
  let b := upperCut P z h
  have hz0 := hδ.trans hsmall
  have hz' := sub_pos.mpr hsmall
  have hb : ∀ i, h ≤ b i := upperCut_ge P hP hz0.le hz
  let Q := shiftedRows P b h hb
  have hQ := shift_integrable P hP hh.le hb
  let π := Q.valuePolicy hQ zero_le_one hz'.le
  let σ := π.pullbackValuesIndexed (display b h) (display_measurable b h)
  have hT := π.expectedDuration_mapValues P (display b h) (display_measurable b h)
    (display_nonneg P hb)
  change π.expectedDuration Q = σ.expectedDuration P at hT
  change optimalCompetitiveRatio - r^2/128 ≤ π.expectedDuration Q at hdur
  rw [hT] at hdur
  have hfloor : 1/4 ≤ σ.expectedDuration P := by
    nlinarith only [hdur, half_le_optimalCompetitiveRatio,hr,hr1]
  have hinit (i : Fin n) : initial Q (z-δ) i + h ≤ b i := by
    have h1 : initial Q (z-δ) i ≤ initial P (z-δ) i :=
      shifted_initial_le P hP hh.le hb hz'.le i
    have h2 := initial_drop P hP hδ hsmall hdrop i
    change _ ≤ initial P z i - h
    linarith only [h1,h2]
  have ha : acceptsAbove σ P b := accepts_initial P Q hQ hz'.le hinit
  have hdom : dominatesPending σ := shifted_domination Q hQ b h hz'.le
  have hsel := cubic_reach_gain P σ b ha hdom hfloor
  have hop : π.scalarObjective Q 1 (z-δ) = optimalScalarValue Q 1 (z-δ) :=
    Q.valuePolicy_optimal hQ zero_lt_one hz'.le
  have hcost := shift_cost P hP hh hb hz' π hop ha
  have hmass : totalMass P b ≤ B := by
    refine (initial_mass_le P hP (half_pos hz0) ?_).trans hB
    intro i
    change _ ≤ initial P z i - h
    linarith only [initial_floor P hP hz0.le i,hz]
  have hA : 0 ≤ totalMass P b := Finset.sum_nonneg fun i _ => rowMass_nonneg _ _ _
  have hover := eligibility_overlap P b
  exact early_mass_bound hA hmass hover.1 hr
    (by linarith only [hrB,half_le_optimalCompetitiveRatio]) hover.2
    (masses_square_le P b r) (hsel.trans hcost) (by linarith only [hdur]) hgap

end

end ProphetSecretary.FixedHorizon
