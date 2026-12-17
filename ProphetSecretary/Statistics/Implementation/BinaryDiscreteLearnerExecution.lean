import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyWork
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyOnline
import ProphetSecretary.Statistics.DiscreteKeyBitBudget
import ProphetSecretary.Statistics.Implementation.RankClockHeights

/-! # Complete binary preparation and causal rank execution -/

set_option synthInstance.maxSize 512

open MeasureTheory
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m J : ℕ}

noncomputable def FairCallSchedule.keyLaw (s : FairCallSchedule) (n : ℕ) : Measure (s.KeySeed n) :=
  Measure.pi (fun _ => sixSampleTreeLaw (independentKeyFairSeedLaw n s.bits) s.level)

instance (s : FairCallSchedule) (n : ℕ) : IsProbabilityMeasure (s.keyLaw n) := by
  unfold FairCallSchedule.keyLaw
  infer_instance

lemma countedBinaryDiscreteLearner_inputLaw (T P : FairCallSchedule) (b : ℕ) :
    MeasurePreserving (fun bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n) =>
      discreteRankInputReal (countedDecodeDiscreteCalibration b bits).1)
      (discreteCalibrationBitsLaw (T.keyLaw n) (P.keyLaw n) b)
      (discreteRankInputLaw (T.keyLaw n) (P.keyLaw n) (2^b) (by positivity)) :=
  countedDecodeDiscreteCalibration_measurePreserving (T.keyLaw n) (P.keyLaw n) b

structure BinaryDiscreteLearnerState (n m J : ℕ) (P : FairCallSchedule) where
  prepared : BinaryDiscretePreparation n m J
  timestamps : Fin n → BinaryRational
  onlineQueries : PolicyQueryArray n J (P.KeySeed n)
  work : ℕ

noncomputable def countedBinaryDiscreteLearnerPrepare (T P : FairCallSchedule) (lo hi : BinaryRational)
    (b : ℕ) (y : Fin n → Fin (2*m) → BinaryRational)
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) : BinaryDiscreteLearnerState n m J P :=
  let decoded := countedDecodeDiscreteCalibration b bits
  let out := countedBinaryKeyDiscretePrepare T P lo hi y decoded.1
  ⟨out,decoded.1.2.2.1,decoded.1.2.2.2,decoded.2+out.work+5⟩

noncomputable def countedBinaryDiscreteLearnerDecision (P : FairCallSchedule)
    (a : BinaryDiscreteLearnerState n m J P) (k i : Fin n) (x : BinaryRational) (H : RankHistory n) : Bool×ℕ :=
  let q := countedBinaryKeyDiscreteDecision P a.prepared (a.timestamps k) x H i a.onlineQueries
  (q.1,q.2+4)

lemma countedBinaryDiscreteLearnerDecision_value [NeZero m] (T P : FairCallSchedule) (lo hi : BinaryRational)
    (b : ℕ) (y : Fin n → Fin (2*m) → BinaryRational)
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n))
    (k i : Fin n) (x : BinaryRational) (H : RankHistory n) :
    (countedBinaryDiscreteLearnerDecision P (countedBinaryDiscreteLearnerPrepare T P lo hi b y bits) k i x H).1=
      (rankDiscreteSamplePolicy (lo.value:ℝ) (hi.value:ℝ)
        (fun q z seed => realDiscreteKeyCall T q Finset.univ 1 z seed) (realDiscreteKeyCall P)).decide
        ((fun i l => ((y i l).value:ℝ)),interpretDiscreteCalibrationBits b bits) k i (x.value:ℝ) H := by
  have h := countedBinaryKeyDiscreteDecision_value T P lo hi y (countedDecodeDiscreteCalibration b bits).1 x H k i
  rw [countedDecodeDiscreteCalibration_value] at h
  exact h

private lemma decodedLearnerGet {A : Type*} {c : ℕ} (f : Fin c → A) (i : Fin c) :
    (Vector.ofFn f).get i=f i := by simp [Vector.get]

lemma countedDecodeDiscreteCalibration_validation_height {TSeed PSeed : Type} (b : ℕ)
    (bits : DiscreteCalibrationBits n m J b TSeed PSeed)
    (l : Fin m) (i : Fin n) :
    RationalHeight (((countedDecodeDiscreteCalibration b bits).1.2.1 l).1.2 i).value b := by
  have h : RationalHeight ((countedBinaryRankOrder b (bits.2.1 l).1).1.2 i).value b := by
    rw [congrFun (countedBinaryRankOrder_times b (bits.2.1 l).1) i]
    exact countedRationalRankClocks_height b (bits.2.1 l).1 i
  simpa only [countedDecodeDiscreteCalibration,decodedLearnerGet] using h

lemma countedDecodeDiscreteCalibration_coin_height {TSeed PSeed : Type} (b : ℕ)
    (bits : DiscreteCalibrationBits n m J b TSeed PSeed) (l : Fin m) :
    RationalHeight (((countedDecodeDiscreteCalibration b bits).1.2.1 l).2.2).value (b+1) := by
  simpa only [countedDecodeDiscreteCalibration,decodedLearnerGet] using
    countedBinaryUpwardUniform_height b (bits.2.1 l).2.2

lemma countedDecodeDiscreteCalibration_online_height {TSeed PSeed : Type} (b : ℕ)
    (bits : DiscreteCalibrationBits n m J b TSeed PSeed) (i : Fin n) :
    RationalHeight ((countedDecodeDiscreteCalibration b bits).1.2.2.1 i).value b := by
  change RationalHeight ((countedBinaryRankOrder b bits.2.2.1).1.2 i).value b
  rw [congrFun (countedBinaryRankOrder_times b bits.2.2.1) i]
  exact countedRationalRankClocks_height b bits.2.2.1 i

lemma countedBinaryDiscreteLearnerPrepare_work (T P : FairCallSchedule) (lo hi : BinaryRational)
    (b : ℕ) (y : Fin n → Fin (2*m) → BinaryRational)
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n))
    (Y M H : ℕ) (hY : ∀ i l,RationalHeight (y i l).value Y)
    (hm : m≤2^M) (hJ : J≤2^H) (hlo : RationalHeight lo.value H) (hhi : RationalHeight hi.value H) :
    (countedBinaryDiscreteLearnerPrepare T P lo hi b y bits).work≤
      discreteInputDecodeWork n m b+binaryDiscreteKeyPrepareWork T P n m J Y M H (Y+b+1)+5 := by
  have hPrep := countedBinaryKeyDiscretePrepare_work T P lo hi y (countedDecodeDiscreteCalibration b bits).1
    Y M H (Y+b+1) hY hm hJ hlo hhi (by omega)
    (fun l i => (countedDecodeDiscreteCalibration_validation_height b bits l i).mono (by omega))
    (fun l => (countedDecodeDiscreteCalibration_coin_height b bits l).mono (by omega))
  exact Nat.add_le_add_right (Nat.add_le_add (countedDecodeDiscreteCalibration_work b bits) hPrep) 5

end ProphetSecretary.Statistics.Calibration
