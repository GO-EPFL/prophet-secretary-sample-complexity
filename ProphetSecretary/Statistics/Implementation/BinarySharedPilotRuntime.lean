import ProphetSecretary.Statistics.Implementation.BinaryDiscreteRuntime
import ProphetSecretary.Statistics.Implementation.SharedPilotBinaryPreparation
import ProphetSecretary.Statistics.Implementation.SharedPilotBinaryOnline
import ProphetSecretary.Statistics.Implementation.SharedPilotBinaryMarks

/-! # The three-block shared-pilot binary runtime -/

set_option maxHeartbeats 800000
set_option maxRecDepth 2048
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

namespace SharedPilotRuntime

noncomputable def width (x : DiscreteExecutionParameters) : ℕ :=x.Y+SharedPilot.fairMarkBits x.n x.m+1

noncomputable def innerParameters (x : DiscreteExecutionParameters) : DiscreteExecutionParameters where
  n := x.n
  m := x.m
  Y :=8+2*width x
  positive_n :=x.positive_n
  two_le :=x.two_le

abbrev Bits (x : DiscreteExecutionParameters) :=
  SharedPilot.MarkArray x.n x.m (Fin (SharedPilot.fairMarkBits x.n x.m)→Bool) ×
    DiscreteCalibrationBits x.n x.m (innerParameters x).grid (innerParameters x).clockBits
      ((innerParameters x).targetSchedule.KeySeed x.n) ((innerParameters x).policySchedule.KeySeed x.n)

structure State (x : DiscreteExecutionParameters) where
  marks : SharedPilot.Marks x.n x.m BinaryRational
  outer : SharedPilot.CountedPreparation BinaryRational x.n x.m
  inner : BinaryDiscreteRuntimeState x.n x.m (innerParameters x).policySchedule
  work : ℕ

def markBitsCast {n m b b' : ℕ} (h : b=b')
    (bits : SharedPilot.MarkArray n m (Fin b→Bool)) : SharedPilot.MarkArray n m (Fin b'→Bool) := by
  cases h
  exact bits

private lemma unpackMarks_cast {n m b b' : ℕ} (h : b=b')
    (bits : SharedPilot.MarkArray n m (Fin b'→Bool)) :
    SharedPilot.countedBinaryUnpackMarks b (markBitsCast h.symm bits)=SharedPilot.countedBinaryUnpackMarks b' bits := by
  cases h
  rfl

noncomputable def prepare (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) : State x :=
  let b := SharedPilot.countedFairMarkBits x.n x.m
  let marks := SharedPilot.countedBinaryUnpackMarks b.1
    (markBitsCast (SharedPilot.countedFairMarkBits_value x.n x.m).symm bits.1)
  let outer := SharedPilot.binaryRawPrepare (by have :=x.two_le; omega) y marks.1.1 marks.1.2.1
  let inner := countedBinaryDiscreteRuntimePrepare (innerParameters x) outer.displayed bits.2
  ⟨marks.1,outer,inner,b.2+marks.2+8*(SharedPilot.markSlots x.n x.m+1)*(b.1+1)+outer.work+inner.work+20⟩

noncomputable def publicOuter (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    SharedPilot.CountedPreparation BinaryRational x.n x.m :=
  let marks := (SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1
  SharedPilot.binaryRawPrepare (by have :=x.two_le; omega) y marks.1 marks.2.1

lemma prepare_outer (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    (prepare x y bits).outer=publicOuter x y bits := by
  have h := unpackMarks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,publicOuter,h]

lemma prepare_inner (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    (prepare x y bits).inner=countedBinaryDiscreteRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2 := by
  have h := unpackMarks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,publicOuter,h]

lemma prepare_marks (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    (prepare x y bits).marks=(SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1 := by
  have h := unpackMarks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,h]

def binaryRankHistoryReal {n : ℕ} (H : SharedPilot.ValueHistory n (Fin n) BinaryRational) : RankHistory n :=
  fun i => (H i).map (fun z => (z.1,(z.2.value:ℝ)))

noncomputable def innerDecision {n m : ℕ} (P : FairCallSchedule) (a : BinaryDiscreteRuntimeState n m P)
    (k i : Fin n) (offer : BinaryRational) (H : SharedPilot.ValueHistory n (Fin n) BinaryRational) : Bool×ℕ :=
  let q := countedBinaryDiscreteDecision (countedBinaryDiscreteKeyCallCached P a.policyCache)
    a.body.prepared (a.body.timestamps k) offer H i a.body.onlineQueries
  (q.1,q.2+4)

lemma innerDecision_eq {n m : ℕ} (P : FairCallSchedule) (a : BinaryDiscreteRuntimeState n m P)
    (k i : Fin n) (offer : BinaryRational) (H : SharedPilot.ValueHistory n (Fin n) BinaryRational) :
    innerDecision P a k i offer H=countedBinaryDiscreteRuntimeDecision P a k i offer (binaryRankHistoryReal H) := by
  have hRank : onlineQueryRank (binaryRankHistoryReal H) i=onlineQueryRank H i :=
    onlineQueryRank_map H (fun z : Fin n×BinaryRational => (z.1,(z.2.value:ℝ))) i
  have hMask : a.body.prepared.active.filter (fun j => j≠i ∧ (binaryRankHistoryReal H j).isNone=true)=
      a.body.prepared.active.filter (fun j => j≠i ∧ (H j).isNone=true) := by
    ext j
    simp only [Finset.mem_filter,binaryRankHistoryReal,Option.isNone_map]
  have hCode : countedBinaryDiscreteDecision (countedBinaryDiscreteKeyCallCached P a.policyCache)
      a.body.prepared (a.body.timestamps k) offer (binaryRankHistoryReal H) i a.body.onlineQueries=
      countedBinaryDiscreteDecision (countedBinaryDiscreteKeyCallCached P a.policyCache)
        a.body.prepared (a.body.timestamps k) offer H i a.body.onlineQueries := by
    unfold countedBinaryDiscreteDecision countedBinaryOnlineCalibration
    rw [hMask,hRank]
  exact congrArg (fun q : Bool×ℕ => (q.1,q.2+4)) hCode.symm

noncomputable def decision (x : DiscreteExecutionParameters) (a : State x)
    (k i : Fin x.n) (offer : BinaryRational) (H : SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational) : Bool×ℕ :=
  SharedPilot.binaryOnline a.outer a.marks.2.2
    (innerDecision (innerParameters x).policySchedule a.inner) k i offer H

noncomputable def preparationWorkBound (x : DiscreteExecutionParameters) : ℕ :=
  SharedPilot.sharedPilotMarkWork x.n x.m+SharedPilot.binaryPreparationWorkBound x.n x.m (width x)+
    ((countedBinaryDiscreteStartup x.n x.m).work+(innerParameters x).executionWork+12)+20

noncomputable def decisionWorkBound (x : DiscreteExecutionParameters) : ℕ :=
  (innerParameters x).executionWork+SharedPilot.binaryOnlineOverhead x.n (width x)

noncomputable def executionWorkBound (x : DiscreteExecutionParameters) : ℕ :=
  preparationWorkBound x+x.n*decisionWorkBound x

noncomputable def bitBudget (x : DiscreteExecutionParameters) : ℕ :=
  (innerParameters x).fairBitBudget+SharedPilot.fairMarkReadBudget x.n x.m

noncomputable def fairReads (x : DiscreteExecutionParameters) (bits : Bits x) : ℕ :=
  discreteKeyBits (innerParameters x).targetSchedule (innerParameters x).policySchedule (innerParameters x).clockBits bits.2+
    SharedPilot.fairMarkReadBudget x.n x.m

lemma fairReads_le (x : DiscreteExecutionParameters) (bits : Bits x) : fairReads x bits≤bitBudget x :=
  Nat.add_le_add_right (discreteKeyBits_le _ _ _ bits.2) _

lemma publicOuter_height (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (hY : ∀ i j,RationalHeight (y i j).value x.Y) :
    SharedPilot.BinaryTaggedHeight (width x) (publicOuter x y bits).cutoff ∧
      RationalHeight (publicOuter x y bits).scale.value (width x) ∧
      ∀ i j,RationalHeight ((publicOuter x y bits).displayed i j).value (innerParameters x).Y := by
  have hMarks := SharedPilot.countedBinaryUnpackMarks_height (SharedPilot.fairMarkBits x.n x.m) bits.1
  exact SharedPilot.binaryRawPrepare_height (show 1≤x.m by have :=x.two_le; omega) y
    (SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1.1
    (SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1.2.1 (width x)
    (fun i j => (hY i j).mono (by unfold width; omega))
    (fun j i => (hMarks.1 j i).mono (by unfold width; omega))
    (fun j i => (hMarks.2.1 j i).mono (by unfold width; omega))

lemma prepare_work_eq (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    (prepare x y bits).work=
      (SharedPilot.countedFairMarkBits x.n x.m).2+
        (SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).2+
        8*(SharedPilot.markSlots x.n x.m+1)*(SharedPilot.fairMarkBits x.n x.m+1)+
        (publicOuter x y bits).work+
        (countedBinaryDiscreteRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2).work+20 := by
  have h := unpackMarks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,publicOuter,h,SharedPilot.countedFairMarkBits_value]

private lemma preparationWork_le_execution (x : DiscreteExecutionParameters) : x.preparationWork≤x.executionWork := by
  unfold DiscreteExecutionParameters.executionWork
  omega

private lemma onlineWork_le_execution (x : DiscreteExecutionParameters) : x.onlineWork≤x.executionWork := by
  have h := Nat.mul_le_mul_right x.onlineWork (show 1≤x.n by have :=x.positive_n; omega)
  simp only [Nat.one_mul] at h
  unfold DiscreteExecutionParameters.executionWork
  omega

lemma prepare_work (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (hY : ∀ i j,RationalHeight (y i j).value x.Y) : (prepare x y bits).work≤preparationWorkBound x := by
  have hMarks := SharedPilot.countedBinaryUnpackMarks_height (SharedPilot.fairMarkBits x.n x.m) bits.1
  have hOuter := SharedPilot.binaryRawPrepare_work (show 1≤x.m by have :=x.two_le; omega) y
    (SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1.1
    (SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1.2.1 (width x)
    (fun i j => (hY i j).mono (by unfold width; omega))
    (fun j i => (hMarks.1 j i).mono (by unfold width; omega))
    (fun j i => (hMarks.2.1 j i).mono (by unfold width; omega))
  have hDisplayed := (publicOuter_height x y bits hY).2.2
  have hInner := DiscreteExecutionParameters.preparation_work (innerParameters x) (publicOuter x y bits).displayed bits.2 hDisplayed
  have hInner' : (countedBinaryDiscreteRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2).work≤
      (countedBinaryDiscreteStartup x.n x.m).work+(innerParameters x).executionWork+12 := by
    rw [countedBinaryDiscreteRuntimePrepare_work_eq]
    exact Nat.add_le_add_right (Nat.add_le_add_left (hInner.trans (preparationWork_le_execution _)) (countedBinaryDiscreteStartup x.n x.m).work) 12
  rw [prepare_work_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (SharedPilot.publicBinaryMarks_hardWork x.n x.m bits.1) hOuter) hInner') 20

lemma decision_work (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (hY : ∀ i j,RationalHeight (y i j).value x.Y) (k i : Fin x.n) (offer : BinaryRational)
    (H : SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational)
    (hOffer : RationalHeight offer.value x.Y)
    (hH : ∀ j t v,H j=some (t,v) → RationalHeight v.value x.Y) :
    (decision x (prepare x y bits) k i offer H).2≤decisionWorkBound x := by
  have hOuter := publicOuter_height x y bits hY
  have hMarks := SharedPilot.countedBinaryUnpackMarks_height (SharedPilot.fairMarkBits x.n x.m) bits.1
  unfold decision
  rw [prepare_outer,prepare_inner,prepare_marks]
  apply SharedPilot.binaryOnline_work _ _ _ _ _ _ _ (width x) (innerParameters x).executionWork
    hOuter.2.1 hOuter.1
    (fun j => (hMarks.2.2 j).mono (by unfold width; omega))
    (hOffer.mono (by unfold width; omega))
    (fun j t v hj => (hH j t v hj).mono (by unfold width; omega))
  intro value hist _ hValue _
  have hI := congrArg Prod.snd (innerDecision_eq (innerParameters x).policySchedule
    (countedBinaryDiscreteRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2) k i value hist)
  have hR := congrArg Prod.snd (countedBinaryDiscreteRuntimeDecision_eq (innerParameters x)
    (publicOuter x y bits).displayed bits.2 k i value (binaryRankHistoryReal hist))
  exact hI.trans_le (hR.trans_le ((DiscreteExecutionParameters.online_work (innerParameters x)
    (publicOuter x y bits).displayed bits.2 hOuter.2.2 k i value (binaryRankHistoryReal hist) hValue).trans
      (onlineWork_le_execution _)))

private lemma addPolynomial {F G : DiscreteExecutionParameters→ℕ}
    (hF : HasPolynomialWorkBound DiscreteExecutionParameters.size F)
    (hG : HasPolynomialWorkBound DiscreteExecutionParameters.size G) :
    HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => F x+G x) :=
  HasPolynomialWorkBound.add DiscreteExecutionParameters.size_pos hF hG
local infixl:65 " +ₚ " => addPolynomial
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

private lemma dimensions_polynomial :
    HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => x.n) ∧
    HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => x.m) ∧
    HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => x.Y) := by
  have h := HasPolynomialWorkBound.size DiscreteExecutionParameters.size
  exact ⟨h.of_le (fun x => by unfold DiscreteExecutionParameters.size; omega),
    h.of_le (fun x => by unfold DiscreteExecutionParameters.size; omega),
    h.of_le (fun x => by unfold DiscreteExecutionParameters.size; omega)⟩

private lemma width_polynomial : HasPolynomialWorkBound DiscreteExecutionParameters.size width := by
  obtain ⟨hn,hm,hY⟩ := dimensions_polynomial
  exact hY +ₚ (SharedPilot.sharedPilotBinaryMarks_polynomial DiscreteExecutionParameters.size_pos hn hm).1 +ₚ
    HasPolynomialWorkBound.const _ 1

private lemma innerSize_polynomial :
    HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => (innerParameters x).size) := by
  obtain ⟨hn,hm,_⟩ := dimensions_polynomial
  let c := HasPolynomialWorkBound.const DiscreteExecutionParameters.size
  exact hn +ₚ hm +ₚ (c 8 +ₚ c 2 *ₚ width_polynomial) +ₚ c 2

private lemma alongInner {F : DiscreteExecutionParameters→ℕ}
    (hF : HasPolynomialWorkBound DiscreteExecutionParameters.size F) :
    HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => F (innerParameters x)) := by
  obtain ⟨C,d,h⟩ := hF
  exact ((HasPolynomialWorkBound.const _ C) *ₚ innerSize_polynomial ^ₚ d).of_le (fun x => h (innerParameters x))

lemma bounds_polynomial :
    HasPolynomialWorkBound DiscreteExecutionParameters.size preparationWorkBound ∧
    HasPolynomialWorkBound DiscreteExecutionParameters.size decisionWorkBound ∧
    HasPolynomialWorkBound DiscreteExecutionParameters.size bitBudget := by
  obtain ⟨hn,hm,_⟩ := dimensions_polynomial
  let c := HasPolynomialWorkBound.const DiscreteExecutionParameters.size
  have hB := width_polynomial
  have hMarks := SharedPilot.sharedPilotBinaryMarks_polynomial DiscreteExecutionParameters.size_pos hn hm
  have hInner := alongInner DiscreteExecutionParameters.resources_polynomial.1
  have hStats : HasPolynomialWorkBound DiscreteExecutionParameters.size
      (fun x => SharedPilot.binaryStatisticsWorkBound x.n x.m (width x)) :=
    (hm +ₚ c 1) *ₚ (c 10220 *ₚ (hB +ₚ c 2) ^ₚ 3) +ₚ
      c 2 *ₚ (hm +ₚ c 1) ^ₚ 2 *ₚ (c 3400 *ₚ (hB +ₚ c 2) ^ₚ 3 +ₚ c 5) +ₚ c 3 *ₚ hm +ₚ c 1 +ₚ
      c 3600 *ₚ (hB +ₚ c 2) ^ₚ 3 +ₚ hm *ₚ ((hn +ₚ c 1) *ₚ (c 10220 *ₚ (hB +ₚ c 2) ^ₚ 3) +ₚ hn +ₚ c 1) +ₚ
      c 6 *ₚ hm +ₚ c 8
  have hPrep : HasPolynomialWorkBound DiscreteExecutionParameters.size
      (fun x => SharedPilot.binaryPreparationWorkBound x.n x.m (width x)) :=
    hStats +ₚ c 3600 *ₚ (hB +ₚ c 10) ^ₚ 3 +ₚ hn *ₚ (c 2 *ₚ hm) *ₚ
      (c 22000 *ₚ (c 2 *ₚ hB +ₚ c 10) ^ₚ 3 +ₚ c 3) +ₚ c 4
  have hOnline : HasPolynomialWorkBound DiscreteExecutionParameters.size
      (fun x => SharedPilot.binaryOnlineOverhead x.n (width x)) :=
    c 6810 *ₚ (hB +ₚ c 2) ^ₚ 3 +ₚ c 13630 *ₚ (hB +ₚ c 2) ^ₚ 3 +ₚ
      c 3600 *ₚ (hB +ₚ c 10) ^ₚ 3 +ₚ (hn +ₚ c 1) *ₚ (c 22000 *ₚ (c 2 *ₚ hB +ₚ c 10) ^ₚ 3 +ₚ c 3) +ₚ c 10
  exact ⟨hMarks.2.2 +ₚ hPrep +ₚ (countedBinaryDiscreteStartup_work_polynomial +ₚ hInner +ₚ c 12) +ₚ c 20,
    hInner +ₚ hOnline,alongInner DiscreteExecutionParameters.resources_polynomial.2 +ₚ hMarks.2.1⟩

/-- The entire three-block implementation has one polynomial bound,
including startup, normalization, cached decisions and every fair word. -/
theorem polynomial_hard_resources : ∃ C d : ℕ,∀ (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (_hY : ∀ i j,RationalHeight (y i j).value x.Y)
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → BinaryRational)
    (histories : Fin x.n → SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational)
    (_hOffers : ∀ j,RationalHeight (offers j).value x.Y)
    (_hHistories : ∀ a j t v,histories a j=some (t,v) → RationalHeight v.value x.Y),
    let a := prepare x y bits
    a.work+(∑ j : Fin x.n,(decision x a (rank j) (identity j) (offers j) (histories j)).2)+fairReads x bits≤C*x.size^d := by
  have hN := DiscreteExecutionParameters.size_pos
  have hn := dimensions_polynomial.1
  have hExec := bounds_polynomial.1 +ₚ hn *ₚ bounds_polynomial.2.1
  obtain ⟨C,d,h⟩ := HasPolynomialWorkBound.add hN hExec bounds_polynomial.2.2
  refine ⟨C,d,?_⟩
  intro x y bits hY rank identity offers histories hOffers hHistories
  have hPrep := prepare_work x y bits hY
  have hSum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
    decision_work x y bits hY (rank j) (identity j) (offers j) (histories j) (hOffers j) (hHistories j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hSum
  exact (Nat.add_le_add (Nat.add_le_add hPrep hSum) (fairReads_le x bits)).trans (h x)

def heightParameters (x : DiscreteExecutionParameters) (Y : ℕ) : DiscreteExecutionParameters :=
  ⟨x.n,x.m,Y,x.positive_n,x.two_le⟩

/-- Input height annotates resource bounds; no runtime choice reads it. -/
lemma bits_height (x : DiscreteExecutionParameters) (Y : ℕ) : Bits (heightParameters x Y)=Bits x := rfl

lemma prepare_work_height (x : DiscreteExecutionParameters) (Y : ℕ)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    (prepare (heightParameters x Y) y bits).work=(prepare x y bits).work := rfl

lemma decision_height (x : DiscreteExecutionParameters) (Y : ℕ)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (k i : Fin x.n) (offer : BinaryRational) (H : SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational) :
    decision (heightParameters x Y) (prepare (heightParameters x Y) y bits) k i offer H=
      decision x (prepare x y bits) k i offer H := rfl

end SharedPilotRuntime
end ProphetSecretary.Statistics.Calibration
