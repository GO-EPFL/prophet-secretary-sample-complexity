import ProphetSecretary.Model.ValueShiftComparison
import ProphetSecretary.Model.ValueTransportLipschitz

/-!
# Regret of a pulled-back shifted optimizer

Stop-loss order gives the value comparison for every measurable bounded
displacement, including positive-part maps that merge values at zero.
Causal pullback preserves arrival observations and duration. Together
these imply the two-displacement regret bound used in `lem:nonzero`.
-/

open MeasureTheory Filter
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The optimum of the displayed instance, executed on original offers,
is within twice the weighted uniform displacement of optimal. -/
theorem Instance.shiftedOptimizer_regret_le (P : Instance n) {H h w c : ℝ}
    (hH : 0≤H) (hh : 0≤h) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (d : Fin n → ℝ → ℝ) (hd : ∀ i,Measurable (d i)) (hb : ∀ i x,|d i x|≤h)
    (hw : 0<w) (hc : 0≤c) :
    let Q := P.shifted d hd
    let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hh hcap d hd hb)
    let π := Q.valuePolicy hQ hw.le hc
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    optimalScalarValue P w c-σ.scalarObjective P w c≤2*w*h := by
  let Q := P.shifted d hd
  let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hh hcap d hd hb)
  let π := Q.valuePolicy hQ hw.le hc
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  have hP := P.integrable_maximum_of_bounded hcap
  have hdispl : ∀ i,∀ᵐ x ∂P.law i,|valueShift d i x-x|≤h :=
    fun i => (P.nonnegative i).mono (fun x hx => valueShift_displacement d hh hb i hx)
  have hValue := P.optimalScalarValue_mapValues_lipschitz hP (valueShift d)
    (measurable_valueShift d hd) (fun _ => Eventually.of_forall (fun _ => le_max_left _ _)) hh hw.le hc hdispl
  have hPolicy := π.scalarObjective_mapValues_le P hP (valueShift d)
    (measurable_valueShift d hd) (fun _ => Eventually.of_forall (fun _ => le_max_left _ _)) hh hw.le c hdispl
  have hOpt := Q.valuePolicy_optimal hQ hw hc
  change |optimalScalarValue Q w c-optimalScalarValue P w c|≤w*h at hValue
  change π.scalarObjective Q w c≤σ.scalarObjective P w c+w*h at hPolicy
  change optimalScalarValue P w c-σ.scalarObjective P w c≤2*w*h
  rw [hOpt] at hPolicy
  linarith only [(abs_le.mp hValue).1,hPolicy]

end ProphetSecretary.Model
