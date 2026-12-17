import ProphetSecretary.Statistics.Implementation.BinarySharedPilotRuntime
import ProphetSecretary.Statistics.Implementation.DiscreteExecutionCorrespondence
import ProphetSecretary.Statistics.Implementation.SharedPilotRankPreparation
import ProphetSecretary.Statistics.Implementation.SharedPilotRationalPreparation

/-! # Exact three-block binary decisions and the shared-pilot rank policy -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 512
open MeasureTheory
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration.SharedPilotRuntime
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

noncomputable def innerLearner (x : DiscreteExecutionParameters) : RankLearner x.n (2*x.m) :=
  executionRankLearner (innerParameters x)

noncomputable def publicMarks (x : DiscreteExecutionParameters) (bits : Bits x) :
    SharedPilot.Marks x.n x.m BinaryRational :=
  (SharedPilot.countedBinaryUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1

noncomputable def referenceInput (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    SharedPilot.Input x.m (innerLearner x).rankToClock :=
  ((fun i j => ((y i j).value:ℝ)),SharedPilot.seedFromMarks (innerLearner x).rankToClock
    (SharedPilot.binaryMarksReal (publicMarks x bits))
    (interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2))

private lemma rawPrepare_real {n m : ℕ} (hm : 1≤m)
    (y : Fin n → Fin (SharedPilot.sampleBudget m) → BinaryRational)
    (pilotTags : Fin m → Fin n → BinaryRational) (innerTags : Fin (2*m) → Fin n → BinaryRational) :
    let q := SharedPilot.binaryRawPrepare hm y pilotTags innerTags
    let r := SharedPilot.countedRawPrepare hm (fun i j => ((y i j).value:ℝ))
      (fun j i => ((pilotTags j i).value:ℝ)) (fun j i => ((innerTags j i).value:ℝ))
    r.cutoff=SharedPilot.rationalPairCast (SharedPilot.binaryTaggedValue q.cutoff) ∧
      r.scale=(q.scale.value:ℝ) ∧ ∀ i j,r.displayed i j=((q.displayed i j).value:ℝ) := by
  let a := fun j i => (((SharedPilot.rawBlocks y).1 i j).value,(pilotTags j i).value)
  let b := fun j i => (((SharedPilot.rawBlocks y).2 i j).value,(innerTags j i).value)
  have h := SharedPilot.binaryRawPrepare_value hm y pilotTags innerTags
  have hCut := SharedPilot.countedPrepare_cutoff_ratCast hm a b
  have hScale := SharedPilot.countedPrepare_scale_ratCast hm a b
  have hDisplay := SharedPilot.countedPrepare_displayed_ratCast hm a b
  exact ⟨hCut.trans (congrArg SharedPilot.rationalPairCast h.1.symm),
    hScale.trans (congrArg (fun q : ℚ => (q:ℝ)) h.2.1.symm),
    fun i j => (hDisplay i j).trans (congrArg (fun q : ℚ => (q:ℝ)) (h.2.2 i j).symm)⟩

lemma referenceInput_preparation (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    let q := publicOuter x y bits
    let r := SharedPilot.prepareInput (show 1≤x.m by have :=x.two_le; omega) (innerLearner x).rankToClock (referenceInput x y bits)
    r.cutoff=SharedPilot.rationalPairCast (SharedPilot.binaryTaggedValue q.cutoff) ∧
      r.scale=(q.scale.value:ℝ) ∧ ∀ i j,r.displayed i j=((q.displayed i j).value:ℝ) :=
  rawPrepare_real (show 1≤x.m by have :=x.two_le; omega) y (publicMarks x bits).1 (publicMarks x bits).2.1

noncomputable def referenceInner (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (k i : Fin x.n) (value : ℝ) (H : RankHistory x.n) : Bool×ℕ :=
  ((innerLearner x).policy.decide
    ((fun i j => (((publicOuter x y bits).displayed i j).value:ℝ)),
      interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2) k i value H,0)

private lemma history_real_value {n : ℕ} (H : SharedPilot.ValueHistory n (Fin n) BinaryRational) :
    SharedPilot.rationalHistoryCast (SharedPilot.binaryHistoryValue H)=binaryRankHistoryReal H := by
  funext i
  cases h : H i <;> simp only [SharedPilot.rationalHistoryCast,SharedPilot.binaryHistoryValue,
    binaryRankHistoryReal,h,Option.map_none,Option.map_some]

lemma innerDecision_value (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (k i : Fin x.n) (value : BinaryRational) (H : SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational) :
    (innerDecision (innerParameters x).policySchedule
      (countedBinaryDiscreteRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2) k i value H).1=
      (referenceInner x y bits k i (value.value:ℝ) (binaryRankHistoryReal H)).1 := by
  have hI := congrArg Prod.fst (innerDecision_eq (innerParameters x).policySchedule
    (countedBinaryDiscreteRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2) k i value H)
  have hR := countedBinaryDiscreteRuntimeDecision_value (innerParameters x) (publicOuter x y bits).displayed bits.2 k i value
    (binaryRankHistoryReal H)
  have hL := executionRankLearner_decide (innerParameters x)
    (fun i j => (((publicOuter x y bits).displayed i j).value:ℝ))
    (interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2) k i (value.value:ℝ) (binaryRankHistoryReal H)
  exact hI.trans (hR.trans hL.symm)

lemma decision_countedReal (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (k i : Fin x.n) (offer : BinaryRational) (H : SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational) :
    (decision x (prepare x y bits) k i offer H).1=
      (SharedPilot.countedOnline
        (SharedPilot.prepareInput (show 1≤x.m by have :=x.two_le; omega) (innerLearner x).rankToClock (referenceInput x y bits))
        (fun i => (((publicMarks x bits).2.2 i).value:ℝ)) (referenceInner x y bits)
        k i (offer.value:ℝ) (binaryRankHistoryReal H)).1 := by
  let q := publicOuter x y bits
  let F := fun k i (value : ℚ) (H : SharedPilot.ValueHistory x.n (Fin x.n) ℚ) =>
    referenceInner x y bits k i (value:ℝ) (SharedPilot.rationalHistoryCast H)
  have hB := SharedPilot.binaryOnline_value q (publicMarks x bits).2.2
    (innerDecision (innerParameters x).policySchedule
      (countedBinaryDiscreteRuntimePrepare (innerParameters x) q.displayed bits.2)) F k i offer H ?_
  · have hr := referenceInput_preparation x y bits
    have hR := SharedPilot.countedOnline_ratCast (SharedPilot.binaryPreparationValue q)
      (SharedPilot.prepareInput (show 1≤x.m by have :=x.two_le; omega) (innerLearner x).rankToClock (referenceInput x y bits))
      hr.1 hr.2.1 (fun i => ((publicMarks x bits).2.2 i).value) F (referenceInner x y bits)
      (fun _ _ _ _ => rfl) k i offer.value (SharedPilot.binaryHistoryValue H)
    have hD : (decision x (prepare x y bits) k i offer H).1=
        (SharedPilot.binaryOnline q (publicMarks x bits).2.2
          (innerDecision (innerParameters x).policySchedule
            (countedBinaryDiscreteRuntimePrepare (innerParameters x) q.displayed bits.2)) k i offer H).1 := by
      unfold decision
      rw [prepare_outer,prepare_inner,prepare_marks]
      rfl
    exact hD.trans (hB.trans (by simpa only [history_real_value] using hR.symm))
  · intro value hist _
    refine (innerDecision_value x y bits k i value hist).trans ?_
    exact congrArg (fun hR => (referenceInner x y bits k i (value.value:ℝ) hR).1) (history_real_value hist).symm

/-- The binary three-block program has exactly the decisions of the
shared-pilot rank reduction of the statistical bounded learner. -/
theorem decision_rankPolicy (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (k i : Fin x.n) (offer : BinaryRational) (H : SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational) :
    (decision x (prepare x y bits) k i offer H).1=
      (SharedPilot.rankPolicy (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)).decide
        (referenceInput x y bits) k i (offer.value:ℝ) (binaryRankHistoryReal H) := by
  have hd := referenceInput_preparation x y bits
  have hDisplay : (SharedPilot.prepareInput (show 1≤x.m by have :=x.two_le; omega)
      (innerLearner x).rankToClock (referenceInput x y bits)).displayed=
      fun i j => (((publicOuter x y bits).displayed i j).value:ℝ) := by
    funext i j
    exact hd.2.2 i j
  have hG : ∀ k i v H,(referenceInner x y bits k i v H).1=(innerLearner x).policy.decide
      ((SharedPilot.prepareInput (show 1≤x.m by have :=x.two_le; omega)
        (innerLearner x).rankToClock (referenceInput x y bits)).displayed,
        SharedPilot.innerSeed (innerLearner x).rankToClock (referenceInput x y bits)) k i v H := by
    intro k i v H
    exact (congrArg (fun d => (innerLearner x).policy.decide
      (d,interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2) k i v H) hDisplay).symm
  exact (decision_countedReal x y bits k i offer H).trans
    (SharedPilot.countedOnline_eq_rankPolicy (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)
      (referenceInput x y bits) (referenceInner x y bits) hG k i (offer.value:ℝ) (binaryRankHistoryReal H))

end ProphetSecretary.Statistics.Calibration.SharedPilotRuntime
