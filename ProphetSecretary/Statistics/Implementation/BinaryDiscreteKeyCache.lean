import ProphetSecretary.Statistics.Implementation.BinaryDiscreteLearnerExecution
import ProphetSecretary.Statistics.BinaryPublicSearch

/-! # Executing scalar calls with cached public integer parameters -/

open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m J : ℕ}

/-- Numeric query parameters, with equality to their public specification. -/
structure BinaryDiscreteKeyCache (s : FairCallSchedule) where
  precision : ℕ
  level : ℕ
  halfCopies : ℕ
  precision_spec : precision=s.bits
  level_spec : level=s.level
  halfCopies_spec : halfCopies=(countedConfidenceLevel s.failure s.confidence).1

def BinaryDiscreteKeyCache.ofSearch (s : FairCallSchedule) (q : BinaryPublicSearchResult)
    (hb : q.precision=s.bits) (hr : q.level=s.level)
    (ha : q.halfCopies=(countedConfidenceLevel s.failure s.confidence).1) : BinaryDiscreteKeyCache s :=
  ⟨q.precision,q.level,q.halfCopies,hb,hr,ha⟩

noncomputable def BinaryDiscreteKeyCache.seed (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s)
    (seed : s.KeySeed n) :
    Fin (2*c.halfCopies+1) → SixSampleTree (IndependentKeyFairSeed n c.precision) c.level := by
  rw [c.halfCopies_spec,c.precision_spec,c.level_spec]
  exact s.rationalKeySeed seed

def countedBinaryDiscreteKeyCallAt (b R a : ℕ) (q : Fin n → Fin m → BinaryRational)
    (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : Fin (2*a+1) → SixSampleTree (IndependentKeyFairSeed n b) R) : BinaryRational×ℕ :=
  let l := countedPredicateFilter (fun i => i∈A) (List.finRange n)
  let rows := countedBinaryCalibrationRows q
  let out := countedBinaryKeyQueryAtLevel rows.1 (l.1,u,z) b R a seed
  (out.value,out.work+rows.2+l.2+3)

noncomputable def countedBinaryDiscreteKeyCallCached (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : s.KeySeed n) : BinaryRational×ℕ :=
  countedBinaryDiscreteKeyCallAt c.precision c.level c.halfCopies q A u z (BinaryDiscreteKeyCache.seed s c seed)

lemma countedBinaryDiscreteKeyCallCached_eq (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : s.KeySeed n) :
    countedBinaryDiscreteKeyCallCached s c q A u z seed=countedBinaryDiscreteKeyCall s q A u z seed := by
  rcases c with ⟨b,R,a,hb,hr,ha⟩
  cases hb
  cases hr
  cases ha
  rfl

private lemma cachedKeyCall_function (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s) :
    countedBinaryDiscreteKeyCallCached (n:=n) (m:=m) s c=countedBinaryDiscreteKeyCall s := by
  funext q A u z seed
  exact countedBinaryDiscreteKeyCallCached_eq s c q A u z seed

noncomputable def countedBinaryKeyDiscretePrepareCached (T P : FairCallSchedule)
    (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P) (lo hi : BinaryRational)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (r : DiscreteRankInput n m J BinaryRational (T.KeySeed n) (P.KeySeed n)) : BinaryDiscretePreparation n m J :=
  let out := countedBinaryDiscretePreparation lo hi
    (fun q z seed => countedBinaryDiscreteKeyCallCached T cT q Finset.univ 1 z seed)
    (countedBinaryDiscreteKeyCallCached P cP) (discreteFirstBlock y) r.1
    (fun l => ((r.2.1 l).1.1,discreteValidationBlock y l,(r.2.1 l).1.2,(r.2.1 l).2.1))
    (fun l => (r.2.1 l).2.2)
  {out with work := out.work+6*(n+1)*(m+1)+5}

lemma countedBinaryKeyDiscretePrepareCached_eq (T P : FairCallSchedule)
    (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P) (lo hi : BinaryRational)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (r : DiscreteRankInput n m J BinaryRational (T.KeySeed n) (P.KeySeed n)) :
    countedBinaryKeyDiscretePrepareCached T P cT cP lo hi y r=countedBinaryKeyDiscretePrepare T P lo hi y r := by
  unfold countedBinaryKeyDiscretePrepareCached countedBinaryKeyDiscretePrepare
  rw [cachedKeyCall_function T cT,cachedKeyCall_function P cP]

noncomputable def countedBinaryKeyDiscreteDecisionCached (P : FairCallSchedule) (cP : BinaryDiscreteKeyCache P)
    (prep : BinaryDiscretePreparation n m J) (t x : BinaryRational)
    (H : RankHistory n) (i : Fin n) (r : PolicyQueryArray n J (P.KeySeed n)) : Bool×ℕ :=
  countedBinaryDiscreteDecision (countedBinaryDiscreteKeyCallCached P cP) prep t x H i r

lemma countedBinaryKeyDiscreteDecisionCached_eq (P : FairCallSchedule) (cP : BinaryDiscreteKeyCache P)
    (prep : BinaryDiscretePreparation n m J) (t x : BinaryRational)
    (H : RankHistory n) (i : Fin n) (r : PolicyQueryArray n J (P.KeySeed n)) :
    countedBinaryKeyDiscreteDecisionCached P cP prep t x H i r=countedBinaryKeyDiscreteDecision P prep t x H i r := by
  unfold countedBinaryKeyDiscreteDecisionCached countedBinaryKeyDiscreteDecision
  rw [cachedKeyCall_function P cP]

noncomputable def countedBinaryDiscreteLearnerPrepareCached (T P : FairCallSchedule)
    (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P) (lo hi : BinaryRational)
    (b : ℕ) (y : Fin n → Fin (2*m) → BinaryRational)
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) : BinaryDiscreteLearnerState n m J P :=
  let decoded := countedDecodeDiscreteCalibration b bits
  let out := countedBinaryKeyDiscretePrepareCached T P cT cP lo hi y decoded.1
  ⟨out,decoded.1.2.2.1,decoded.1.2.2.2,decoded.2+out.work+5⟩

lemma countedBinaryDiscreteLearnerPrepareCached_eq (T P : FairCallSchedule)
    (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P) (lo hi : BinaryRational)
    (b : ℕ) (y : Fin n → Fin (2*m) → BinaryRational)
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    countedBinaryDiscreteLearnerPrepareCached T P cT cP lo hi b y bits=
      countedBinaryDiscreteLearnerPrepare T P lo hi b y bits := by
  simp only [countedBinaryDiscreteLearnerPrepareCached,countedBinaryDiscreteLearnerPrepare,
    countedBinaryKeyDiscretePrepareCached_eq]

noncomputable def countedBinaryDiscreteLearnerDecisionCached (P : FairCallSchedule) (cP : BinaryDiscreteKeyCache P)
    (a : BinaryDiscreteLearnerState n m J P) (k i : Fin n) (x : BinaryRational) (H : RankHistory n) : Bool×ℕ :=
  let q := countedBinaryKeyDiscreteDecisionCached P cP a.prepared (a.timestamps k) x H i a.onlineQueries
  (q.1,q.2+4)

lemma countedBinaryDiscreteLearnerDecisionCached_eq (P : FairCallSchedule) (cP : BinaryDiscreteKeyCache P)
    (a : BinaryDiscreteLearnerState n m J P) (k i : Fin n) (x : BinaryRational) (H : RankHistory n) :
    countedBinaryDiscreteLearnerDecisionCached P cP a k i x H=countedBinaryDiscreteLearnerDecision P a k i x H := by
  unfold countedBinaryDiscreteLearnerDecisionCached countedBinaryDiscreteLearnerDecision
  rw [countedBinaryKeyDiscreteDecisionCached_eq]

end ProphetSecretary.Statistics.Calibration
