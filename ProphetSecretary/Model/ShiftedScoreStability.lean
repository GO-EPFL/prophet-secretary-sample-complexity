import ProphetSecretary.Model.ShiftedOptimizerRegret
import ProphetSecretary.Stability.DurationScoreStability

/-!
# Duration response of the shifted optimizer

The twice-displacement regret bound and the information identity give
a dimension-independent fourth-root error. Both score expectations
refer to policies fixed on the original product law.
-/

open MeasureTheory
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

/-- The square roots retain all constants and avoid any unspecified
uniformity in the finite number of identities. -/
theorem Instance.shiftedScore_duration_stability (P : Instance n) {H h w c : ℝ}
    (hH : 0≤H) (hh : 0≤h) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i x,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0)
    (hw : 0<w) (hc : 0<c) :
    let d := fun i x => h*g i x
    let hd := fun i => (hg i).const_mul h
    let hB := fun i x => (abs_mul h (g i x)).trans_le
      (by rw [abs_of_nonneg hh]; simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb i x) hh)
    let Q := P.shifted d hd
    let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hh hcap d hd hB)
    let π := Q.valuePolicy hQ hw.le hc.le
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    let π₀ := P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le
    |σ.expectedDurationScore P g-π₀.expectedDurationScore P g|≤
      Real.sqrt (information P.law g)*Real.sqrt (Real.sqrt (16*w*h/c)) := by
  let d := fun i x => h*g i x
  let hd := fun i => (hg i).const_mul h
  have hB : ∀ i x,|d i x|≤h := by
    intro i x
    rw [abs_mul,abs_of_nonneg hh]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb i x) hh
  let Q := P.shifted d hd
  let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hh hcap d hd hB)
  let π := Q.valuePolicy hQ hw.le hc.le
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  let hP := P.integrable_maximum_of_bounded hcap
  let π₀ := P.valuePolicy hP hw.le hc.le
  have hOpt := P.valuePolicy_optimal hP hw hc.le
  have hStab := σ.durationScore_regret_bound π₀ P hP hw hc hOpt g hg hb hm
  have hRegret := P.shiftedOptimizer_regret_le hH hh hcap d hd hB hw hc.le
  change optimalScalarValue P w c-σ.scalarObjective P w c≤2*w*h at hRegret
  have hScale : 8*(optimalScalarValue P w c-σ.scalarObjective P w c)/c≤16*w*h/c := by
    apply div_le_div_of_nonneg_right _ hc.le
    linarith only [hRegret]
  change |σ.expectedDurationScore P g-π₀.expectedDurationScore P g|≤_
  exact hStab.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hScale)) (Real.sqrt_nonneg _))

end ProphetSecretary.Model
