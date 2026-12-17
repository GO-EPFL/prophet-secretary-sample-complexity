import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyCalls
import ProphetSecretary.Statistics.Implementation.BinaryDiscretePreparation
import ProphetSecretary.Statistics.Implementation.DiscreteRationalPreparation
import ProphetSecretary.Statistics.Implementation.DiscreteRankExecution
import ProphetSecretary.Statistics.Implementation.DiscreteBinaryInputs

/-! # Binary realization of discrete preparation with independent-key queries -/

open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m J : ℕ}

noncomputable def realDiscreteKeyCall (s : FairCallSchedule) : ContinuationEstimator n m (s.KeySeed n) :=
  fun q A u z seed => (scalarKeyFairQuery (scalarPlannerClampRows q) s.bits (A,(u,z)) s.level
    (s.failure:ℝ) s.realConfidence seed).value

def discreteFirstBlock {K : Type} (y : Fin n → Fin (2*m) → K) : Fin n → Fin m → K :=
  fun i j => y (blockIndex (.inl (i,j))).1 (blockIndex (.inl (i,j))).2

def discreteValidationBlock {K : Type} (y : Fin n → Fin (2*m) → K) : Fin m → Fin n → K :=
  fun l i => y (blockIndex (.inr (i,l))).1 (blockIndex (.inr (i,l))).2

noncomputable def countedBinaryKeyDiscretePrepare (T P : FairCallSchedule) (lo hi : BinaryRational)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (r : DiscreteRankInput n m J BinaryRational (T.KeySeed n) (P.KeySeed n)) : BinaryDiscretePreparation n m J :=
  let out := countedBinaryDiscretePreparation lo hi
    (fun q z seed => countedBinaryDiscreteKeyCall T q Finset.univ 1 z seed)
    (countedBinaryDiscreteKeyCall P) (discreteFirstBlock y) r.1
    (fun l => ((r.2.1 l).1.1,discreteValidationBlock y l,(r.2.1 l).1.2,(r.2.1 l).2.1))
    (fun l => (r.2.1 l).2.2)
  {out with work := out.work+6*(n+1)*(m+1)+5}

lemma countedBinaryKeyDiscretePrepare_work_eq (T P : FairCallSchedule) (lo hi : BinaryRational)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (r : DiscreteRankInput n m J BinaryRational (T.KeySeed n) (P.KeySeed n)) :
    (countedBinaryKeyDiscretePrepare T P lo hi y r).work=
      (countedBinaryDiscretePreparation lo hi
        (fun q z seed => countedBinaryDiscreteKeyCall T q Finset.univ 1 z seed)
        (countedBinaryDiscreteKeyCall P) (discreteFirstBlock y) r.1
        (fun l => ((r.2.1 l).1.1,discreteValidationBlock y l,(r.2.1 l).1.2,(r.2.1 l).2.1))
        (fun l => (r.2.1 l).2.2)).work+6*(n+1)*(m+1)+5 := rfl

lemma discreteFirstBlock_real (y : Fin n → Fin (2*m) → BinaryRational) :
    (fun i l => ((discreteFirstBlock y i l).value:ℝ))=
      reservoirCoordinates.symm (trainingAndValidation (fun i l => ((y i l).value:ℝ))).1 := rfl

lemma discreteValidationBlock_real (y : Fin n → Fin (2*m) → BinaryRational) :
    (fun l i => ((discreteValidationBlock y l i).value:ℝ))=
      (trainingAndValidation (fun i l => ((y i l).value:ℝ))).2 := rfl

lemma countedBinaryKeyDiscretePrepare_value [NeZero m] (T P : FairCallSchedule) (lo hi : BinaryRational)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (r : DiscreteRankInput n m J BinaryRational (T.KeySeed n) (P.KeySeed n)) :
    let out := countedBinaryKeyDiscretePrepare T P lo hi y r
    let yR := fun i l => ((y i l).value:ℝ)
    (fun i l => ((out.rows i l).value:ℝ))=
      calibratedReservoir (reservoirCoordinates.symm (trainingAndValidation yR).1) ∧
    out.selected=(prepareRankDiscreteCalibration (lo.value:ℝ) (hi.value:ℝ)
      (fun q z seed => realDiscreteKeyCall T q Finset.univ 1 z seed) (realDiscreteKeyCall P)
      (yR,discreteRankInputReal r)).2 := by
  let q := discreteFirstBlock y
  let profile := fun l : Fin m => ((r.2.1 l).1.1,discreteValidationBlock y l,(r.2.1 l).1.2,(r.2.1 l).2.1)
  let targetQ := fun (q : Fin n → Fin m → ℚ) (z : ℚ) (seed : T.KeySeed n) =>
    countedRationalDiscreteKeyCall T q Finset.univ 1 z seed
  let estimateQ := countedRationalDiscreteKeyCall (n:=n) (m:=m) P
  let targetR := fun (q : Reservoir n m) (z : ℝ) (seed : T.KeySeed n) =>
    (realDiscreteKeyCall T q Finset.univ 1 z seed,0)
  let estimateR := fun (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (seed : P.KeySeed n) =>
    (realDiscreteKeyCall P q A u z seed,0)
  have hBin := countedBinaryDiscretePreparation_value lo hi
    (fun q z seed => countedBinaryDiscreteKeyCall T q Finset.univ 1 z seed) targetQ
    (by intro q z seed; simpa only [targetQ,BinaryRational.one_value] using
      countedBinaryDiscreteKeyCall_value T q Finset.univ 1 z seed)
    (countedBinaryDiscreteKeyCall P) estimateQ (countedBinaryDiscreteKeyCall_value P)
    q r.1 profile (fun l => (r.2.1 l).2.2)
  have hRows := discreteStoredInput_ratCast (4*(Nat.clog 2 m:ℚ)) (fun i l => (q i l).value)
  have hCast := countedDiscretePreparation_ratCast lo.value hi.value (4*(Nat.clog 2 m:ℚ))
    targetQ targetR (by
      intro q z seed
      change ((countedRationalDiscreteKeyCall T q Finset.univ 1 z seed).1:ℝ)=
        (scalarKeyFairQuery (scalarPlannerClampRows (fun i l => (q i l:ℝ))) T.bits
          (Finset.univ,(1,(z:ℝ))) T.level (T.failure:ℝ) T.realConfidence seed).value
      simpa only [Rat.cast_one] using countedRationalDiscreteKeyCall_real_value T q Finset.univ 1 z seed)
    estimateQ estimateR (countedRationalDiscreteKeyCall_real_value P)
    (fun i l => (q i l).value) r.1 (fun l => binaryCalibrationRankProfileValue (profile l))
    (fun l => ((r.2.1 l).2.2).value)
  have hc : ((4*(Nat.clog 2 m:ℚ):ℚ):ℝ)=calibratedCountCutoff m := by
    norm_num [calibratedCountCutoff]
  rw [hc] at hRows hCast
  have hSelected := countedRankDiscretePrepare_selected (lo.value:ℝ) (hi.value:ℝ) targetR estimateR
    (fun i l => ((y i l).value:ℝ)) (discreteRankInputReal r)
  constructor
  · have h := congrArg (fun a i l => (a i l:ℝ)) hBin.1
    change (fun i l => (((countedBinaryDiscretePreparation lo hi _ _ q r.1 profile _).rows i l).value:ℝ))=
      calibrationRowsCast (discreteStoredInput (4*(Nat.clog 2 m:ℚ)) (fun i l => (q i l).value)) at h
    rw [←hRows] at h
    rw [discreteStoredInput_value] at h
    exact h
  · exact hBin.2.trans (hCast.trans hSelected)

end ProphetSecretary.Statistics.Calibration
