import ProphetSecretary.Statistics.CalibratedPolicyFamily
import ProphetSecretary.Statistics.CalibrationInterpolation
import Mathlib.Data.Vector.Basic

/-! # Finite coefficient and observation data for calibration execution -/

open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
variable {K : Type} [Field K] [LinearOrder K]

def countedKnotScan (v : ℕ → K) (rho : K) (j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (j,1)
  | k+1 => if rho≤v (j+1) then (j+1,4)
    else let q := countedKnotScan v rho (j+1) k; (q.1,q.2+4)

omit [Field K] in
lemma countedKnotScan_work (v : ℕ → K) (rho : K) (j k : ℕ) :
    (countedKnotScan v rho j k).2≤4*k+1 := by
  induction k generalizing j with
  | zero => simp [countedKnotScan]
  | succ k ih =>
    rw [countedKnotScan]
    have h := ih (j+1)
    split_ifs <;> dsimp only <;> omega

lemma countedKnotScan_value [IsStrictOrderedRing K] (v : ℕ → K) (rho : K) (j k : ℕ) :
    (countedKnotScan v rho j k).1=j+calibrationCrossing (fun a => v (j+a)) rho k := by
  induction k generalizing j with
  | zero => simp [countedKnotScan,calibrationCrossing]
  | succ k ih =>
    rw [countedKnotScan,calibrationCrossing]
    split_ifs
    · rfl
    · dsimp only
      rw [ih]
      rw [show (fun a => v (j+1+a))=(fun a => v (j+(a+1))) by funext a; congr 1; omega]
      omega

abbrev CalibrationRankProfile (n J : ℕ) (K PSeed : Type) :=
  Equiv.Perm (Fin n) × ((Fin n → K) × ((Fin n → K) × PolicyQueryArray n J PSeed))

private lemma vector_get_ofFn {α : Type*} {k : ℕ} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def storedCalibrationCoefficient (J : ℕ) (zlo zhi : K) : ℕ → K :=
  let a : Vector K (J+1) := Vector.ofFn fun j => zlo+(j.val : K)/(J : K)*(zhi-zlo)
  fun k => a.get (coefficientIndex J k)

lemma storedCalibrationCoefficient_value (J : ℕ) (zlo zhi : ℝ) :
    storedCalibrationCoefficient J zlo zhi=familyCoefficient zlo zhi J := by
  funext k
  simp only [storedCalibrationCoefficient,vector_get_ofFn,coefficientIndex,familyCoefficient]


end ProphetSecretary.Statistics.Calibration
