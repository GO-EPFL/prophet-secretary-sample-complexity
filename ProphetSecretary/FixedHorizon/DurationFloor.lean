import ProphetSecretary.Model.DurationCoefficientValue
import ProphetSecretary.Reach.Robust

/-! # Duration estimates for fixed base optimizers -/

open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model
variable {n : ℕ}

lemma gap_support (P : Instance n) (π : RandomizedPolicy n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z t : ℝ} (ht : 0 ≤ t)
    (hopt : π.scalarObjective P 1 z = optimalScalarValue P 1 z) :
    scalarGap P 1 z + (t-z) * (π.expectedDuration P - optimalCompetitiveRatio) ≤
      scalarGap P 1 t := by
  have hs := scalarObjective_le_optimal π P hP zero_le_one ht
  rw [π.scalarObjective_eq P hP] at hs hopt
  unfold scalarGap
  nlinarith only [hs,hopt]

/-- At a small scalar gap the optimal mean duration cannot be far below
the global benchmark. The displacement h can also be used at gap zero. -/
theorem optimal_duration_floor (P : Instance n) (π : RandomizedPolicy n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z h : ℝ}
    (hz : 0 < z) (hh : 0 < h) (hsmall : h ≤ z / 2)
    (hopt : π.scalarObjective P 1 z = optimalScalarValue P 1 z) :
    optimalCompetitiveRatio - (scalarGap P 1 z / h + 2*h/z) ≤ π.expectedDuration P := by
  have hsec := P.durationCoefficient_secondDifference_le hP zero_lt_one hz hh.le hsmall
  have hminus := gap_support P π hP (t := z-h) (by linarith) hopt
  have hplus := scalarGap_nonnegative P hP zero_le_one (add_pos hz hh).le
  have hc : scalarGap P 1 (z+h) + scalarGap P 1 (z-h) - 2*scalarGap P 1 z ≤
      2*h^2/z := by
    unfold scalarGap
    linarith only [hsec]
  apply le_of_mul_le_mul_left _ hh
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hh.ne', ← mul_div_assoc]
  rw [show h * (2*h) = 2*h^2 by ring]
  linarith only [hc,hminus,hplus]

/-- A supporting-line comparison for a policy with nonzero regret. -/
theorem gap_of_selected_policy (P : Instance n) (π : RandomizedPolicy n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z z₀ : ℝ} (h₀ : 0 ≤ z₀) :
    scalarGap P 1 z ≤ scalarGap P 1 z₀ +
      (optimalScalarValue P 1 z - π.scalarObjective P 1 z) +
      (z-z₀) * (π.expectedDuration P - optimalCompetitiveRatio) := by
  have hs := scalarObjective_le_optimal π P hP zero_le_one h₀
  rw [π.scalarObjective_eq P hP] at hs ⊢
  unfold scalarGap
  linarith only [hs]

end ProphetSecretary.FixedHorizon
