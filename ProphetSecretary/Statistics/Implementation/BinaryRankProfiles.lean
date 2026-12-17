import ProphetSecretary.Statistics.Implementation.CalibrationExecutionData
import ProphetSecretary.Statistics.BinaryCalibrationPrimitive
import ProphetSecretary.Statistics.CountedOnlineCalibration

/-! # Binary rank profiles and cached active identities -/

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
variable {n m J : ℕ} {PSeed : Type}

def binaryCalibrationRankProfileValue (d : CalibrationRankProfile n J CalibrationBinary PSeed) :
    CalibrationRankProfile n J ℚ PSeed :=
  (d.1,((fun i => (d.2.1 i).value),((fun i => (d.2.2.1 i).value),d.2.2.2)))

lemma binaryCalibrationActive_rank {q : Fin n → Fin m → ℚ} {A : Finset (Fin n)}
    (hA : A=Finset.univ.filter (fun i : Fin n =>
        (List.finRange m).any (fun j => decide (0<q i j))=true))
    (p : Equiv.Perm (Fin n)) (k : Fin n) :
    A.filter (fun i => k<p.symm i)=rankContinuationSet q p k := by
  ext i
  simp [hA,rankContinuationSet,and_comm]

lemma binaryCalibrationActive_online {q : Fin n → Fin m → ℚ} {A : Finset (Fin n)} {Obs : Type}
    (hA : A=Finset.univ.filter (fun i : Fin n =>
        (List.finRange m).any (fun j => decide (0<q i j))=true))
    (hist : Fin n → Option Obs) (k : Fin n) :
    A.filter (fun i => i≠k ∧ (hist i).isNone=true)=onlineContinuationSet q hist k := by
  ext i
  simp [hA,onlineContinuationSet,and_comm,and_assoc]


end ProphetSecretary.Statistics.Calibration
