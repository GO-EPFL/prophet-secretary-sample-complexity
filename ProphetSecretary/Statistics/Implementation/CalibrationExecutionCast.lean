import ProphetSecretary.Statistics.Implementation.CalibrationExecutionData
import ProphetSecretary.Statistics.RationalCalibrationLoops
import ProphetSecretary.Statistics.ScalarPlannerRational
import Mathlib.Data.Rat.BigOperators

/-! # Rational interpretation of finite calibration data -/

namespace ProphetSecretary.Statistics.Calibration

lemma countedKnotScan_ratCast (v : ℕ → ℚ) (ρ : ℚ) (j k : ℕ) :
    countedKnotScan (fun i => (v i : ℝ)) (ρ : ℝ) j k=countedKnotScan v ρ j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [countedKnotScan,Rat.cast_le,ih]

lemma storedCalibrationCoefficient_ratCast (J : ℕ) (zlo zhi : ℚ) (k : ℕ) :
    ((storedCalibrationCoefficient J zlo zhi k : ℚ) : ℝ) =
      storedCalibrationCoefficient J (zlo : ℝ) (zhi : ℝ) k := by
  have hGet {K : Type} {n : ℕ} (f : Fin n → K) (i : Fin n) :
      (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt
  simp only [storedCalibrationCoefficient,hGet]
  change ((zlo+((coefficientIndex J k).val : ℚ)/(J : ℚ)*(zhi-zlo) : ℚ) : ℝ) =
    (zlo : ℝ)+((coefficientIndex J k).val : ℝ)/(J : ℝ)*((zhi : ℝ)-(zlo : ℝ))
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_sub]

lemma calibrationArrayCast_getD (a : Array ℚ) (j : ℕ) (d : ℚ) :
    ((a[j]?.getD d : ℚ) : ℝ)=((calibrationArrayCast a)[j]?).getD (d : ℝ) := by
  simp only [calibrationArrayCast,Array.getElem?_map,Option.getD_map]


end ProphetSecretary.Statistics.Calibration
