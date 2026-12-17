import ProphetSecretary.Statistics.Implementation.RealFairDiscreteRuntime
import ProphetSecretary.Statistics.Implementation.SharedPilotRealMarks
import ProphetSecretary.Statistics.Implementation.SharedPilotRankPreparation
import ProphetSecretary.Statistics.Implementation.DiscreteExecutionCorrespondence

/-! # The complete real-arithmetic shared-pilot runtime

One array of `3m` observations supplies the shared pilot and two fresh blocks.
Both order statistics use the same tagged pilot rows, with horizon scale
`128` times the stored quantile. The bounded runtime uses the same finite
fair words as the binary implementation and accepts arbitrary real offers.
-/
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration.RealSharedPilotRuntime
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

noncomputable def innerParameters (x : DiscreteExecutionParameters) : DiscreteExecutionParameters :=
  ⟨x.n,x.m,0,x.positive_n,x.two_le⟩

abbrev Bits (x : DiscreteExecutionParameters) :=
  SharedPilot.MarkArray x.n x.m (Fin (SharedPilot.fairMarkBits x.n x.m)→Bool) ×
    DiscreteCalibrationBits x.n x.m (innerParameters x).grid (innerParameters x).clockBits
      ((innerParameters x).targetSchedule.KeySeed x.n) ((innerParameters x).policySchedule.KeySeed x.n)

structure State (x : DiscreteExecutionParameters) where
  marks : SharedPilot.Marks x.n x.m ℝ
  outer : SharedPilot.CountedPreparation ℝ x.n x.m
  inner : RealFairRuntimeState x.n x.m (innerParameters x).policySchedule
  work : ℕ

def markWordsCast {n m b b' : ℕ} (h : b=b')
    (bits : SharedPilot.MarkArray n m (Fin b→Bool)) : SharedPilot.MarkArray n m (Fin b'→Bool) := by
  cases h
  exact bits

private lemma marks_cast {n m b b' : ℕ} (h : b=b')
    (bits : SharedPilot.MarkArray n m (Fin b'→Bool)) :
    SharedPilot.countedRealUnpackMarks b (markWordsCast h.symm bits)=SharedPilot.countedRealUnpackMarks b' bits := by
  cases h
  rfl

noncomputable def prepare (x : DiscreteExecutionParameters)
    (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x) : State x :=
  let b := SharedPilot.countedFairMarkBits x.n x.m
  let marks := SharedPilot.countedRealUnpackMarks b.1
    (markWordsCast (SharedPilot.countedFairMarkBits_value x.n x.m).symm bits.1)
  let outer := SharedPilot.countedRawPrepare (by have :=x.two_le; omega) y marks.1.1 marks.1.2.1
  let inner := countedRealRuntimePrepare (innerParameters x) outer.displayed bits.2
  ⟨marks.1,outer,inner,b.2+marks.2+8*(SharedPilot.markSlots x.n x.m+1)*(b.1+1)+outer.work+inner.work+20⟩

noncomputable def publicMarks (x : DiscreteExecutionParameters) (bits : Bits x) : SharedPilot.Marks x.n x.m ℝ :=
  (SharedPilot.countedRealUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).1

noncomputable def publicOuter (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m))
    (bits : Bits x) : SharedPilot.CountedPreparation ℝ x.n x.m :=
  SharedPilot.countedRawPrepare (show 1≤x.m by have :=x.two_le; omega) y (publicMarks x bits).1 (publicMarks x bits).2.1

lemma prepare_outer (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x) :
    (prepare x y bits).outer=publicOuter x y bits := by
  have h := marks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,publicOuter,publicMarks,h]

lemma prepare_inner (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x) :
    (prepare x y bits).inner=countedRealRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2 := by
  have h := marks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,publicOuter,publicMarks,h]

lemma prepare_marks (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x) :
    (prepare x y bits).marks=publicMarks x bits := by
  have h := marks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,publicMarks,h]

noncomputable def decision (x : DiscreteExecutionParameters) (s : State x)
    (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) : Bool×ℕ :=
  SharedPilot.countedOnline s.outer s.marks.2.2
    (countedRealRuntimeDecision (innerParameters x).policySchedule s.inner) k i offer H

noncomputable def innerLearner (x : DiscreteExecutionParameters) : RankLearner x.n (2*x.m) :=
  executionRankLearner (innerParameters x)

noncomputable def referenceInput (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m))
    (bits : Bits x) : SharedPilot.Input x.m (innerLearner x).rankToClock :=
  (y,SharedPilot.seedFromMarks (innerLearner x).rankToClock
    (SharedPilot.unpackMarks (SharedPilot.fairMarkDecoder (SharedPilot.fairMarkBits x.n x.m) bits.1))
    (interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2))

lemma referenceInput_preparation (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m))
    (bits : Bits x) :
    SharedPilot.prepareInput (show 1≤x.m by have :=x.two_le; omega) (innerLearner x).rankToClock (referenceInput x y bits)=
      publicOuter x y bits := by
  unfold publicOuter publicMarks referenceInput
  rw [SharedPilot.countedRealUnpackMarks_value]
  exact (SharedPilot.countedRawPrepare_real _ _ _).symm

lemma decision_rankPolicy (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m))
    (bits : Bits x) (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    (decision x (prepare x y bits) k i offer H).1=
      (SharedPilot.rankPolicy (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)).decide
        (referenceInput x y bits) k i offer H := by
  unfold decision
  rw [prepare_outer,prepare_inner,prepare_marks,←referenceInput_preparation]
  have hTags : (publicMarks x bits).2.2=SharedPilot.onlineTags (innerLearner x).rankToClock (referenceInput x y bits) :=
    congrArg (fun a : SharedPilot.Marks x.n x.m ℝ => a.2.2)
      (SharedPilot.countedRealUnpackMarks_value (SharedPilot.fairMarkBits x.n x.m) bits.1)
  rw [hTags]
  apply SharedPilot.countedOnline_eq_rankPolicy
  intro k i v H
  rw [referenceInput_preparation]
  have hR := countedRealRuntimeDecision_value (innerParameters x) (publicOuter x y bits).displayed bits.2 k i v H
  have hL := executionRankLearner_decide (innerParameters x) (publicOuter x y bits).displayed
    (interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2) k i v H
  exact hR.trans hL.symm

/-- The current action agrees with the actual marked statistical rank
policy on every training array, bit tape and observed prefix. -/
theorem decision_markedRankPolicy (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m))
    (bits : Bits x) (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    (decision x (prepare x y bits) k i offer H).1=
      (SharedPilot.markedRankPolicy (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)
        (SharedPilot.fairMarkDecoder (SharedPilot.fairMarkBits x.n x.m))).decide
        (y,(bits.1,interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2)) k i offer H :=
  decision_rankPolicy x y bits k i offer H

noncomputable def preparationWorkBound (x : DiscreteExecutionParameters) : ℕ :=
  SharedPilot.realSharedPilotMarkWork x.n x.m+SharedPilot.preparationWorkBound x.n x.m+
    ((countedBinaryDiscreteStartup x.n x.m).work+1000+(12*x.m+9)+(innerParameters x).realExecutionBudget+12)+20

noncomputable def decisionWorkBound (x : DiscreteExecutionParameters) : ℕ :=
  (innerParameters x).realExecutionBudget+15*x.n+20

noncomputable def executionWorkBound (x : DiscreteExecutionParameters) : ℕ :=preparationWorkBound x+x.n*decisionWorkBound x
noncomputable def bitBudget (x : DiscreteExecutionParameters) : ℕ :=
  (innerParameters x).realBitBudget+SharedPilot.fairMarkReadBudget x.n x.m
noncomputable def fairReads (x : DiscreteExecutionParameters) (bits : Bits x) : ℕ :=
  discreteKeyBits (innerParameters x).targetSchedule (innerParameters x).policySchedule (innerParameters x).clockBits bits.2+
    SharedPilot.fairMarkReadBudget x.n x.m

lemma fairReads_le (x : DiscreteExecutionParameters) (bits : Bits x) : fairReads x bits≤bitBudget x :=
  Nat.add_le_add_right (discreteKeyBits_le _ _ _ bits.2) _

lemma prepare_work_eq (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x) :
    (prepare x y bits).work=(SharedPilot.countedFairMarkBits x.n x.m).2+
      (SharedPilot.countedRealUnpackMarks (SharedPilot.fairMarkBits x.n x.m) bits.1).2+
      8*(SharedPilot.markSlots x.n x.m+1)*(SharedPilot.fairMarkBits x.n x.m+1)+
      (publicOuter x y bits).work+(countedRealRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2).work+20 := by
  have h := marks_cast (SharedPilot.countedFairMarkBits_value x.n x.m) bits.1
  simp only [prepare,publicOuter,publicMarks,h,SharedPilot.countedFairMarkBits_value]

lemma prepare_work (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x) :
    (prepare x y bits).work≤preparationWorkBound x := by
  rw [prepare_work_eq]
  have hMarks := SharedPilot.publicRealMarks_hardWork x.n x.m bits.1
  have hOuter := SharedPilot.countedPrepare_work (show 1≤x.m by have :=x.two_le; omega)
    (fun r i => ((SharedPilot.rawBlocks y).1 i r,(publicMarks x bits).1 r i))
    (fun r i => ((SharedPilot.rawBlocks y).2 i r,(publicMarks x bits).2.1 r i))
  have hInner := countedRealRuntimePrepare_work (innerParameters x) (publicOuter x y bits).displayed bits.2
  have hBody : (innerParameters x).realPreparationBudget≤(innerParameters x).realExecutionBudget := by
    unfold DiscreteExecutionParameters.realExecutionBudget
    omega
  change (publicOuter x y bits).work≤SharedPilot.preparationWorkBound x.n x.m at hOuter
  unfold preparationWorkBound
  change (countedRealRuntimePrepare (innerParameters x) (publicOuter x y bits).displayed bits.2).work≤
    (countedBinaryDiscreteStartup x.n x.m).work+1000+(12*x.m+9)+(innerParameters x).realPreparationBudget+12 at hInner
  omega

lemma decision_work (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x)
    (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    (decision x (prepare x y bits) k i offer H).2≤decisionWorkBound x := by
  unfold decision
  rw [prepare_outer,prepare_inner,prepare_marks]
  apply SharedPilot.countedOnline_work (W:=(innerParameters x).realExecutionBudget)
  intro t j v hist
  have h := countedRealRuntimeDecision_work (innerParameters x) (publicOuter x y bits).displayed bits.2 t j v hist
  have hn : 1≤(innerParameters x).n := x.positive_n
  have hMul : (innerParameters x).realOnlineBudget≤(innerParameters x).n*(innerParameters x).realOnlineBudget := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((innerParameters x).realOnlineBudget) hn
  have hBudget : (innerParameters x).realOnlineBudget≤(innerParameters x).realExecutionBudget := by
    unfold DiscreteExecutionParameters.realExecutionBudget
    omega
  exact h.trans hBudget

private def dimensionSize (x : DiscreteExecutionParameters) : ℕ :=x.n+x.m+2
private lemma dimensionSize_pos (x : DiscreteExecutionParameters) : 0<dimensionSize x := by unfold dimensionSize; omega
private lemma inner_polynomial {f : DiscreteExecutionParameters→ℕ}
    (hf : HasPolynomialWorkBound DiscreteExecutionParameters.size f) :
    HasPolynomialWorkBound dimensionSize (fun x => f (innerParameters x)) := by
  obtain ⟨C,d,h⟩ := hf
  refine ⟨C,d,fun x => ?_⟩
  simpa only [innerParameters,DiscreteExecutionParameters.size,Nat.add_zero,dimensionSize] using h (innerParameters x)

lemma resources_polynomial : HasPolynomialWorkBound dimensionSize executionWorkBound ∧ HasPolynomialWorkBound dimensionSize bitBudget := by
  let c := HasPolynomialWorkBound.const dimensionSize
  let add {F G : DiscreteExecutionParameters→ℕ} (hF : HasPolynomialWorkBound dimensionSize F) (hG : HasPolynomialWorkBound dimensionSize G) :=
    HasPolynomialWorkBound.add dimensionSize_pos hF hG
  let mul := @HasPolynomialWorkBound.mul DiscreteExecutionParameters dimensionSize
  let pow := @HasPolynomialWorkBound.pow DiscreteExecutionParameters dimensionSize
  have hs := HasPolynomialWorkBound.size dimensionSize
  have hn : HasPolynomialWorkBound dimensionSize (fun x => x.n) := hs.of_le (fun x => by unfold dimensionSize; omega)
  have hm : HasPolynomialWorkBound dimensionSize (fun x => x.m) := hs.of_le (fun x => by unfold dimensionSize; omega)
  have hMarks := SharedPilot.sharedPilotRealMarks_polynomial dimensionSize_pos hn hm
  have hOuter : HasPolynomialWorkBound dimensionSize (fun x => SharedPilot.preparationWorkBound x.n x.m) := by
    have hStats := add (add (mul (c 32) (pow (add hm (c 1)) 2))
      (mul (mul (c 32) (add hm (c 1))) (add hn (c 1)))) (c 32)
    simpa only [SharedPilot.preparationWorkBound,SharedPilot.statisticsWorkBound] using
      add (add hStats (mul (mul (c 30) hn) hm)) (c 4)

  have hInner := inner_polynomial DiscreteExecutionParameters.real_resources_polynomial.1
  have hStartup := inner_polynomial countedBinaryDiscreteStartup_work_polynomial
  have hCold := add (add (add (add hStartup (c 1000)) (add (mul (c 12) hm) (c 9))) hInner) (c 12)
  have hPrep : HasPolynomialWorkBound dimensionSize preparationWorkBound := add (add (add hMarks.2.2 hOuter) hCold) (c 20)
  have hOnline : HasPolynomialWorkBound dimensionSize decisionWorkBound := add (add hInner (mul (c 15) hn)) (c 20)
  exact ⟨add hPrep (mul hn hOnline),add (inner_polynomial DiscreteExecutionParameters.real_resources_polynomial.2) hMarks.2.1⟩

/-- The complete `3m` pipeline has uniform hard operation and fair-draw
bounds, independent of the real values observed on any outcome. -/
theorem polynomial_hard_resources : ∃ C d : ℕ,∀ (x : DiscreteExecutionParameters)
    (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x)
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → ℝ) (histories : Fin x.n → RankHistory x.n),
    let a := prepare x y bits
    a.work+(∑ j : Fin x.n,(decision x a (rank j) (identity j) (offers j) (histories j)).2)+fairReads x bits≤C*(x.n+x.m+2)^d := by
  obtain ⟨C,d,h⟩ := HasPolynomialWorkBound.add dimensionSize_pos resources_polynomial.1 resources_polynomial.2
  refine ⟨C,d,?_⟩
  intro x y bits rank identity offers histories
  have hPrep := prepare_work x y bits
  have hSum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => decision_work x y bits (rank j) (identity j) (offers j) (histories j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hSum
  have hBits := fairReads_le x bits
  have hBound := h x
  dsimp only [dimensionSize,executionWorkBound] at hBound
  omega

end ProphetSecretary.Statistics.Calibration.RealSharedPilotRuntime
