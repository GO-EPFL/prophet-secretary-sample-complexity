import ProphetSecretary.Statistics.Implementation.RealFairKeyCallCached
import ProphetSecretary.Statistics.Implementation.RealFairGridInputs
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyCache
import ProphetSecretary.Statistics.DiscreteArithmeticExecution

/-! # The same finite-bit learner in real arithmetic

The initializer supplies the numerical grid and cached scalar-call metadata.
The two observed real sample blocks and independent finite words are prepared
once. The online callback reads one current timestamp and the observed prefix.
-/
set_option maxHeartbeats 1400000
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n m J : ℕ}

noncomputable def countedRealCachedFairCall (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s)
    (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (seed : s.KeySeed n) : ℝ × ℕ :=
  countedRealFairCallAt c.level c.precision c.halfCopies q A u z (BinaryDiscreteKeyCache.seed s c seed)

lemma countedRealCachedFairCall_value (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s)
    (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (seed : s.KeySeed n) :
    (countedRealCachedFairCall s c q A u z seed).1=realDiscreteKeyCall s q A u z seed := by
  rcases c with ⟨b,R,a,hb,hr,ha⟩
  cases hb
  cases hr
  cases ha
  have haR : (countedConfidenceLevel s.failure s.confidence).1=
      (countedConfidenceLevel (s.failure:ℝ) s.realConfidence).1 :=
    (congrArg Prod.fst (countedConfidenceLevel_ratCast s.failure s.confidence s.realConfidence)).symm
  have h := countedRealFairCallAt_value s.level s.bits _ (s.failure:ℝ) s.realConfidence haR q A u z
    (s.rationalKeySeed seed)
  have hSeed : (fun j => s.rationalKeySeed seed (Fin.cast
      (show 2*(countedConfidenceLevel s.failure s.confidence).1+1=confidenceCopyCount (s.failure:ℝ) s.realConfidence by
        rw [haR]; rfl).symm j))=seed := by
    funext j
    apply congrArg seed
    apply Fin.ext
    rfl
  exact h.trans (congrArg (calibrationKeyFairCall s.level s.bits (s.failure:ℝ) s.realConfidence q A u z) hSeed)

lemma countedRealCachedFairCall_work (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s)
    (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (seed : s.KeySeed n) :
    (countedRealCachedFairCall s c q A u z seed).2≤realFairCallWorkBound n m c.level c.precision (2*c.halfCopies+1) :=
  countedRealFairCallAt_work _ _ _ q A u z _

noncomputable def countedRealRankPrepareAt {TSeed PSeed : Type}
    (lo hi cutoff : ℝ) (target : Reservoir n m → ℝ → TSeed → ℝ×ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (y : Reservoir n (2*m)) (r : DiscreteRankInput n m J ℝ TSeed PSeed) : CountedDiscretePreparation ℝ n m J :=
  countedDiscretePreparation lo hi cutoff target estimate (discreteFirstBlock y) r.1
    (fun l => ((r.2.1 l).1.1,discreteValidationBlock y l,(r.2.1 l).1.2,(r.2.1 l).2.1))
    (fun l => (r.2.1 l).2.2)

lemma countedRealRankPrepareAt_eq {TSeed PSeed : Type}
    (lo hi : ℝ) (target : Reservoir n m → ℝ → TSeed → ℝ×ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (y : Reservoir n (2*m)) (r : DiscreteRankInput n m J ℝ TSeed PSeed) :
    countedRealRankPrepareAt lo hi (calibratedCountCutoff m) target estimate y r=
      countedRankDiscretePrepare lo hi target estimate y r := rfl

noncomputable def countedRealRankDecision {PSeed : Type} (lo hi : ℝ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (prep : CountedDiscretePreparation ℝ n m J) (times : Fin n → ℝ)
    (query : PolicyQueryArray n J PSeed) (k i : Fin n) (x : ℝ) (H : RankHistory n) : Bool×ℕ :=
  countedOnlineCalibrationDecision (familyCoefficient lo hi J) (estimate prep.rows) prep.rows false
    prep.selected (times k) x H i query

lemma countedRealRankDecision_work {PSeed : Type} (lo hi : ℝ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (prep : CountedDiscretePreparation ℝ n m J) (times : Fin n → ℝ)
    (query : PolicyQueryArray n J PSeed) (k i : Fin n) (x : ℝ) (H : RankHistory n) (W : ℕ)
    (hW : ∀ A u z s,(estimate prep.rows A u z s).2≤W) :
    (countedRealRankDecision lo hi estimate prep times query k i x H).2≤
      n*(m+4)+10+(J+1)*(W+2) := countedOnlineCalibrationDecision_work_le _ _ _ _ _ _ _ _ _ _ _ hW

lemma countedRealRankDecision_value [NeZero m] {PSeed : Type} (lo hi : ℝ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (q : Reservoir n m) (j : Fin (J+1)) (prep : CountedDiscretePreparation ℝ n m J)
    (hRows : prep.rows=calibratedReservoir q) (hIndex : prep.selected=j)
    (times : Fin n → ℝ) (query : PolicyQueryArray n J PSeed) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    (countedRealRankDecision lo hi estimate prep times query k i x H).1=
      (preparedDiscretePolicy lo hi (fun q A u z s => (estimate q A u z s).1) (q,j)).clockToRank.decide
        (times,query) k i x H := by
  let f := fun a : Fin n × ℝ => (times a.1,a.2)
  let H' : History n := fun l => (H l).map f
  have h := countedArithmeticDiscreteDecision_value lo hi estimate q j prep hRows hIndex (times k) x H' i query
  change _=(preparedDiscretePolicy lo hi (fun q A u z s => (estimate q A u z s).1) (q,j)).decide
    query (times k) i x H'
  rw [←h]
  unfold countedRealRankDecision countedArithmeticDiscreteDecision countedOnlineCalibrationDecision
  rw [onlineContinuationSet_map prep.rows H f i,onlineQueryRank_map H f i]

structure RealFairLearnerState (n m J : ℕ) (P : FairCallSchedule) where
  prepared : CountedDiscretePreparation ℝ n m J
  timestamps : Fin n → ℝ
  onlineQueries : PolicyQueryArray n J (P.KeySeed n)
  work : ℕ

noncomputable def countedRealFairLearnerPrepare (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) : RealFairLearnerState n m J P :=
  let r := countedRealDiscreteInputs b bits
  let prep := countedRealRankPrepareAt lo hi cutoff
    (fun q z s => countedRealCachedFairCall T cT q Finset.univ 1 z s)
    (countedRealCachedFairCall P cP) y r.1
  ⟨prep,r.1.2.2.1,r.1.2.2.2,r.2+prep.work+6*(n+1)*(m+1)+5⟩

noncomputable def countedRealFairLearnerDecision (P : FairCallSchedule) (cP : BinaryDiscreteKeyCache P) (lo hi : ℝ)
    (s : RealFairLearnerState n m J P) (k i : Fin n) (x : ℝ) (H : RankHistory n) : Bool×ℕ :=
  countedRealRankDecision lo hi (countedRealCachedFairCall P cP) s.prepared s.timestamps s.onlineQueries k i x H

lemma countedRealFairLearnerPrepare_prepared (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (hCut : cutoff=calibratedCountCutoff m) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits).prepared=
      countedRankDiscretePrepare lo hi (fun q z s => countedRealCachedFairCall T cT q Finset.univ 1 z s)
        (countedRealCachedFairCall P cP) y (countedRealDiscreteInputs b bits).1 := by
  subst cutoff
  rfl

lemma countedRealFairLearnerPrepare_rows [NeZero m] (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (hCut : cutoff=calibratedCountCutoff m) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits).prepared.rows=
      calibratedReservoir (discreteFirstBlock y) := by
  rw [countedRealFairLearnerPrepare_prepared T P cT cP lo hi cutoff hCut b y bits]
  exact countedRankDiscretePrepare_rows lo hi (fun q z s => countedRealCachedFairCall T cT q Finset.univ 1 z s)
    (countedRealCachedFairCall P cP) y (countedRealDiscreteInputs b bits).1

lemma countedRealFairLearnerPrepare_selected [NeZero m] (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (hCut : cutoff=calibratedCountCutoff m) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits).prepared.selected=
      (prepareRankDiscreteCalibration lo hi (fun q z s => realDiscreteKeyCall T q Finset.univ 1 z s)
        (realDiscreteKeyCall P) (y,interpretDiscreteCalibrationBits b bits)).2 := by
  rw [countedRealFairLearnerPrepare_prepared T P cT cP lo hi cutoff hCut b y bits]
  have h := countedRankDiscretePrepare_selected lo hi
    (fun q z s => countedRealCachedFairCall T cT q Finset.univ 1 z s)
    (countedRealCachedFairCall P cP) y (countedRealDiscreteInputs b bits).1
  have hT : (fun (q : Reservoir n m) z s => (countedRealCachedFairCall T cT q Finset.univ 1 z s).1)=
      (fun (q : Reservoir n m) z s => realDiscreteKeyCall T q Finset.univ 1 z s) := by
    funext q z s
    exact countedRealCachedFairCall_value T cT q Finset.univ 1 z s
  have hP : (fun (q : Reservoir n m) A u z s => (countedRealCachedFairCall P cP q A u z s).1)=realDiscreteKeyCall (n:=n) (m:=m) P := by
    funext q A u z s
    exact countedRealCachedFairCall_value P cP q A u z s
  simpa only [countedRealDiscreteInputs_value,hT,hP] using h

lemma countedRealFairLearnerPrepare_timestamps (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits).timestamps=
      (interpretDiscreteCalibrationBits b bits).2.2.1 :=
  congrArg (fun r : DiscreteRankInput n m J ℝ (T.KeySeed n) (P.KeySeed n) => r.2.2.1) (countedRealDiscreteInputs_value b bits)

lemma countedRealFairLearnerPrepare_queries (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits).onlineQueries=
      (interpretDiscreteCalibrationBits b bits).2.2.2 := rfl

/-- Exact current-action agreement with the same fair-key and finite-grid
rank learner used in the statistical guarantee. -/
lemma countedRealFairLearnerDecision_value [NeZero m] (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (hCut : cutoff=calibratedCountCutoff m) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n))
    (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    (countedRealFairLearnerDecision P cP lo hi
      (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits) k i x H).1=
      (rankDiscreteSamplePolicy lo hi (fun q z s => realDiscreteKeyCall T q Finset.univ 1 z s)
        (realDiscreteKeyCall P)).decide (y,interpretDiscreteCalibrationBits b bits) k i x H := by
  let q := discreteFirstBlock y
  let prep := (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits).prepared
  let r := interpretDiscreteCalibrationBits b bits
  have hRows := countedRealFairLearnerPrepare_rows T P cT cP lo hi cutoff hCut b y bits
  have hIndex := countedRealFairLearnerPrepare_selected T P cT cP lo hi cutoff hCut b y bits
  have h := countedRealRankDecision_value lo hi (countedRealCachedFairCall P cP) q
    (prepareRankDiscreteCalibration lo hi (fun q z s => realDiscreteKeyCall T q Finset.univ 1 z s)
      (realDiscreteKeyCall P) (y,r)).2 prep hRows hIndex
    r.2.2.1 r.2.2.2 k i x H
  have hP : (fun (q : Reservoir n m) A u z s => (countedRealCachedFairCall P cP q A u z s).1)=realDiscreteKeyCall (n:=n) (m:=m) P := by
    funext q A u z s
    exact countedRealCachedFairCall_value P cP q A u z s
  have hFirst : (prepareRankDiscreteCalibration lo hi
      (fun q z s => realDiscreteKeyCall T q Finset.univ 1 z s) (realDiscreteKeyCall P)
      (y,interpretDiscreteCalibrationBits b bits)).1=q := rfl
  unfold countedRealFairLearnerDecision
  rw [countedRealFairLearnerPrepare_timestamps,countedRealFairLearnerPrepare_queries]
  simpa only [hP,rankDiscreteSamplePolicy,preparedDiscretePolicy,Policy.clockToRank,hFirst] using h

def realFairLearnerPreparationWork (n m J b RT bT CT RP bP CP : ℕ) : ℕ :=
  realDiscreteInputsWork n m b+discretePreparationWorkBound n m J
    (realFairCallWorkBound n m RT bT CT) (realFairCallWorkBound n m RP bP CP)+6*(n+1)*(m+1)+5

def realFairLearnerOnlineWork (n m J RP bP CP : ℕ) : ℕ :=
  n*(m+4)+10+(J+1)*(realFairCallWorkBound n m RP bP CP+2)

lemma countedRealFairLearnerPrepare_work (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    (countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits).work≤
      realFairLearnerPreparationWork n m J b cT.level cT.precision (2*cT.halfCopies+1) cP.level cP.precision (2*cP.halfCopies+1) := by
  have hD := countedRealDiscreteInputs_work b bits
  have hPrep := countedDiscretePreparation_work lo hi cutoff
    (fun q z s => countedRealCachedFairCall T cT q Finset.univ 1 z s)
    (countedRealCachedFairCall P cP) (discreteFirstBlock y) (countedRealDiscreteInputs b bits).1.1
    (fun l => (((countedRealDiscreteInputs b bits).1.2.1 l).1.1,discreteValidationBlock y l,
      ((countedRealDiscreteInputs b bits).1.2.1 l).1.2,((countedRealDiscreteInputs b bits).1.2.1 l).2.1))
    (fun l => ((countedRealDiscreteInputs b bits).1.2.1 l).2.2)
    (realFairCallWorkBound n m cT.level cT.precision (2*cT.halfCopies+1)) (realFairCallWorkBound n m cP.level cP.precision (2*cP.halfCopies+1))
    (fun z s => countedRealCachedFairCall_work T cT _ Finset.univ 1 z s)
    (fun A u z s => countedRealCachedFairCall_work P cP _ A u z s)
  change (countedRealDiscreteInputs b bits).2+
    (countedDiscretePreparation lo hi cutoff
      (fun q z s => countedRealCachedFairCall T cT q Finset.univ 1 z s) (countedRealCachedFairCall P cP)
      (discreteFirstBlock y) (countedRealDiscreteInputs b bits).1.1
      (fun l => (((countedRealDiscreteInputs b bits).1.2.1 l).1.1,discreteValidationBlock y l,
        ((countedRealDiscreteInputs b bits).1.2.1 l).1.2,((countedRealDiscreteInputs b bits).1.2.1 l).2.1))
      (fun l => ((countedRealDiscreteInputs b bits).1.2.1 l).2.2)).work+6*(n+1)*(m+1)+5≤_
  unfold realFairLearnerPreparationWork
  omega

lemma countedRealFairLearnerDecision_work (P : FairCallSchedule) (cP : BinaryDiscreteKeyCache P) (lo hi : ℝ)
    (s : RealFairLearnerState n m J P) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    (countedRealFairLearnerDecision P cP lo hi s k i x H).2≤
      realFairLearnerOnlineWork n m J cP.level cP.precision (2*cP.halfCopies+1) :=
  countedRealRankDecision_work lo hi (countedRealCachedFairCall P cP) s.prepared s.timestamps s.onlineQueries k i x H
    (realFairCallWorkBound n m cP.level cP.precision (2*cP.halfCopies+1))
    (fun A u z r => countedRealCachedFairCall_work P cP s.prepared.rows A u z r)

end ProphetSecretary.Statistics.Calibration
