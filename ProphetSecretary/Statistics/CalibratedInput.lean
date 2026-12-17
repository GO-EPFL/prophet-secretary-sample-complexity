import ProphetSecretary.Statistics.CalibrationCountCutoff
import ProphetSecretary.Statistics.PremiumMean

/-!
# The empirical-or-zero design input

The first block supplies the product empirical law precisely when its
positive count passes the deterministic integer-logarithm cutoff. Every
later planner query therefore has a hard bound on its design tail count.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m : ℕ} [NeZero m]

noncomputable def calibratedCountCutoff (m : ℕ) : ℝ := 4*(Nat.clog 2 m : ℝ)

noncomputable def calibratedInput (y : (Fin n × Fin m) → ℝ) : Instance n :=
  if empiricalPositiveCount y≤calibratedCountCutoff m then trainingInstance y else zeroInstance n

omit [NeZero m] in
lemma measurableSet_calibratedInput_empirical :
    MeasurableSet {y : (Fin n × Fin m) → ℝ | empiricalPositiveCount y≤calibratedCountCutoff m} :=
  measurableSet_le measurable_empiricalPositiveCount measurable_const

lemma calibratedInput_eq_empirical {y : (Fin n × Fin m) → ℝ}
    (h : empiricalPositiveCount y≤calibratedCountCutoff m) : calibratedInput y=trainingInstance y := if_pos h

lemma calibratedInput_eq_zero {y : (Fin n × Fin m) → ℝ}
    (h : calibratedCountCutoff m<empiricalPositiveCount y) : calibratedInput y=zeroInstance n := if_neg (not_le.mpr h)

lemma calibratedInput_law (y : (Fin n × Fin m) → ℝ) (i : Fin n) :
    (calibratedInput y).law i=if empiricalPositiveCount y≤calibratedCountCutoff m then
      empiricalLaw (fun j : Fin m => max 0 (y (i,j))) else Measure.dirac 0 := by
  unfold calibratedInput
  split_ifs <;> rfl

lemma calibratedInput_positiveCount (y : (Fin n × Fin m) → ℝ) :
    (calibratedInput y).positiveCount≤calibratedCountCutoff m := by
  by_cases h : empiricalPositiveCount y≤calibratedCountCutoff m
  · rw [calibratedInput_eq_empirical h,← empiricalPositiveCount_eq]
    exact h
  · rw [calibratedInput_eq_zero (lt_of_not_ge h)]
    simp only [Instance.positiveCount,Instance.tailCount,zeroInstance]
    simp [calibratedCountCutoff]

lemma calibratedInput_integrable (y : (Fin n × Fin m) → ℝ) :
    Integrable Instance.maximum (calibratedInput y).valuesLaw := by
  unfold calibratedInput
  split_ifs
  · exact totalEmpiricalInstance_integrable _
  · exact zeroInstance_integrable _

lemma calibratedInput_bounded (y : (Fin n × Fin m) → ℝ) (hy : ∀ i j,y (i,j)≤1) :
    ∀ i,∀ᵐ x ∂(calibratedInput y).law i,x≤1 := by
  unfold calibratedInput
  split_ifs
  · exact totalEmpiricalInstance_bounded _ zero_le_one hy
  · intro i
    simp [zeroInstance]

end ProphetSecretary.Statistics.Calibration
