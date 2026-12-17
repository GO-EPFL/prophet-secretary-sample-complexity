import ProphetSecretary.Statistics.ScalarKeyWork
import ProphetSecretary.Statistics.ScalarKeyQuery

/-! # Counted confidence queries for the empirical independent-key planner -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ} {Value : Type*}

def countedScalarKeySinglePrepared [Field Value] [LinearOrder Value]
    (rows : Vector (List Value) n) (p : Fin n → Value) (β : Value)
    (x : ScalarPlannerListState n Value) (r : ℕ) (t : SixSampleTree ((Fin n → Value) × (Fin n → Value)) r) :
    Value × ℕ :=
  let w := (countedScalarKeyRecursion rows p).sixEstimate r x t
  (β * w.1, w.2 + 3)

lemma countedScalarKeySinglePrepared_value (y : (i : Fin n) → Fin (k i) → ℝ)
    (p : Fin n → ℝ) (hp : p = plannerPositiveProbability y) (β : ℝ)
    (x : ScalarPlannerListState n ℝ) (hx : scalarKeyValid x)
    (hβ : β = scalarPlannerWeight y (scalarPlannerListInterpret x).1)
    (r : ℕ) (t : SixSampleTree (IndependentKeySeed n) r) :
    (countedScalarKeySinglePrepared (plannerStoredRows y) p β x r t).1 =
      (scalarKeySingle y (scalarPlannerListInterpret x) r t).1 := by
  simp only [countedScalarKeySinglePrepared, hβ, countedScalarKeyEstimate_value y p hp r x hx t,
    scalarKeySingle]

lemma countedScalarKeySinglePrepared_work [Field Value] [LinearOrder Value]
    (rows : Vector (List Value) n) (p : Fin n → Value) (β : Value) (m : ℕ)
    (hRows : ∀ i, (rows.get i).length ≤ m)
    (x : ScalarPlannerListState n Value) (hx : scalarKeyValid x)
    (r : ℕ) (t : SixSampleTree ((Fin n → Value) × (Fin n → Value)) r) :
    (countedScalarKeySinglePrepared rows p β x r t).2 ≤
      100 * (scalarKeyPrimitiveBound n m+1) * 13 ^ r + 3 := by
  have h := countedScalarKeyEstimate_work rows p m hRows r x hx t
  have hMul := Nat.mul_le_mul_left (100*(scalarKeyPrimitiveBound n m+1)) (sixSampleTreeWork_le r t)
  exact Nat.add_le_add_right (h.trans hMul) 3

/-- All copies read the same stored probabilities and root weight. -/
def countedScalarKeyQueryAtLevel [Field Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (rows : Vector (List Value) n) (x : ScalarPlannerListState n Value) (r : ℕ)
    (pFail : Value) (H : ∃ j : ℕ, (1 / 4 : Value) ^ j ≤ pFail)
    (seed : Fin (confidenceCopyCount pFail H) → SixSampleTree ((Fin n → Value) × (Fin n → Value)) r) :
    MedianCopiesResult Value :=
  let prepared := countedPlannerProbabilities rows
  let p := plannerProbabilityRead prepared.1
  let frame := countedScalarPlannerFrame p x
  if frame.1.active.isEmpty then
    { value := frame.1.emptyValue, work := prepared.2 + frame.2 + 2, copies := 0 }
  else
    let q := confidenceMedianCopies pFail H (countedScalarKeySinglePrepared rows p frame.1.weight x r) seed
    { value := clipFive q.value, work := prepared.2 + frame.2 + q.work + 5, copies := q.copies }

/-- The arithmetic query returns the same estimate as the confidence-
amplified scalar planner, including the exact empty-state return. -/
theorem countedScalarKeyQueryAtLevel_value (y : (i : Fin n) → Fin (k i) → ℝ)
    (x : ScalarPlannerListState n ℝ) (hx : scalarKeyValid x) (r : ℕ)
    (pFail : ℝ) (H : ∃ j : ℕ, (1 / 4 : ℝ) ^ j ≤ pFail)
    (seed : Fin (confidenceCopyCount pFail H) → SixSampleTree (IndependentKeySeed n) r) :
    (countedScalarKeyQueryAtLevel (plannerStoredRows y) x r pFail H seed).value =
      (scalarKeyQueryAtLevel y (scalarPlannerListInterpret x) r pFail H seed).value := by
  let prepared := countedPlannerProbabilities (plannerStoredRows y)
  let p := plannerProbabilityRead prepared.1
  let frame := countedScalarPlannerFrame p x
  have hp : p = plannerPositiveProbability y := by
    funext i
    exact countedPlannerProbabilities_ofFn y i
  have hFlag : frame.1.active.isEmpty =
      (scalarKeyRecursion y).isEmpty (scalarPlannerListInterpret x) :=
    countedScalarPlannerFrame_empty y p hp x
  have hβ : frame.1.weight = scalarPlannerWeight y (scalarPlannerListInterpret x).1 :=
    countedScalarPlannerFrame_weight y p hp x hx.1
  have hCall (t : SixSampleTree (IndependentKeySeed n) r) :
      (countedScalarKeySinglePrepared (plannerStoredRows y) p frame.1.weight x r t).1 =
        (scalarKeySingle y (scalarPlannerListInterpret x) r t).1 :=
    countedScalarKeySinglePrepared_value y p hp frame.1.weight x hx hβ r t
  unfold countedScalarKeyQueryAtLevel scalarKeyQueryAtLevel
  dsimp only
  by_cases he : frame.1.active.isEmpty = true
  · have he' : (scalarKeyRecursion y).isEmpty (scalarPlannerListInterpret x) = true := hFlag.symm.trans he
    change (if frame.1.active.isEmpty then _ else _ : MedianCopiesResult ℝ).value = _
    simp only [he, he', if_true]
    rfl
  · have he' : ¬ (scalarKeyRecursion y).isEmpty (scalarPlannerListInterpret x) = true :=
      fun h => he (hFlag.trans h)
    change (if frame.1.active.isEmpty then _ else _ : MedianCopiesResult ℝ).value = _
    simp only [if_neg he, if_neg he', confidenceMedianCopies_value]
    apply congrArg clipFive
    apply congrArg (sortedMedian (countedConfidenceLevel pFail H).1)
    funext i
    exact hCall (seed i)

/-- Arithmetic and random-read work for the actual confidence query. The
bound holds on every supplied raw seed family. -/
theorem countedScalarKeyQueryAtLevel_work [Field Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (rows : Vector (List Value) n) (m : ℕ) (hRows : ∀ i, (rows.get i).length ≤ m)
    (x : ScalarPlannerListState n Value) (hx : scalarKeyValid x) (r : ℕ)
    (pFail : Value) (H : ∃ j : ℕ, (1 / 4 : Value) ^ j ≤ pFail)
    (seed : Fin (confidenceCopyCount pFail H) → SixSampleTree ((Fin n → Value) × (Fin n → Value)) r) :
    (countedScalarKeyQueryAtLevel rows x r pFail H seed).work ≤
      20 * (n + 1) * (m + 1) + 40 * (n + 1) +
        confidenceCopyCount pFail H * (100 * (scalarKeyPrimitiveBound n m+1) * 13 ^ r + 3) +
          10 * (confidenceCopyCount pFail H + 1) ^ 2 + 5 := by
  let prepared := countedPlannerProbabilities rows
  let p := plannerProbabilityRead prepared.1
  let frame := countedScalarPlannerFrame p x
  let call := countedScalarKeySinglePrepared rows p frame.1.weight x r
  have hPrep : prepared.2 ≤ 20 * (n + 1) * (m + 1) := countedPlannerProbabilities_work rows m hRows
  have hFrame : frame.2 ≤ 40 * (n + 1) := countedScalarPlannerFrame_work p x hx.1
  have hMedian := confidenceMedianCopies_work pFail H call seed
    (100 * (scalarKeyPrimitiveBound n m+1) * 13 ^ r + 3)
    (fun t => countedScalarKeySinglePrepared_work rows p frame.1.weight m hRows x hx r t)
  unfold countedScalarKeyQueryAtLevel
  dsimp only
  by_cases he : frame.1.active.isEmpty = true
  · change (if frame.1.active.isEmpty then _ else _ : MedianCopiesResult Value).work ≤ _
    rw [if_pos he]
    change prepared.2 + frame.2 + 2 ≤ _
    omega
  · change (if frame.1.active.isEmpty then _ else _ : MedianCopiesResult Value).work ≤ _
    rw [if_neg he]
    change prepared.2 + frame.2 + (confidenceMedianCopies pFail H call seed).work + 5 ≤ _
    omega

/-- The counted program has the confidence guarantee of the weighted
recursion, and the hard work bound of its actual arithmetic operations. -/
theorem countedScalarKeyQueryAtLevel_correct [∀ i, NeZero (k i)]
    (y : (i : Fin n) → Fin (k i) → ℝ) (hy : ∀ i j, 0 ≤ y i j) (hcap : ∀ i j, y i j ≤ 1)
    (m : ℕ) (hk : ∀ i, k i ≤ m) (x : ScalarPlannerListState n ℝ) (hx : scalarKeyValid x)
    (r : ℕ) (h pFail : ℝ) (hh : 0 < h) (hp : 0 < pFail) (hp1 : pFail < 1)
    (H : ∃ j : ℕ, (1 / 4 : ℝ) ^ j ≤ pFail)
    (hprec : (scalarPlannerWeight y (scalarPlannerListInterpret x).1) ^ 2 * (1 / 3 : ℝ) ^ r/16 ≤ h ^ 2 / 64) :
    let C := confidenceCopyCount pFail H
    let call := countedScalarKeyQueryAtLevel (plannerStoredRows y) x r pFail H
    Measurable (fun seed => (call seed).value) ∧
      (Measure.pi (fun _ : Fin C => sixSampleTreeLaw (independentKeySeedLaw n) r)).real
        {seed | h < |(call seed).value - scalarPlannerValue y hy (scalarPlannerListInterpret x)|} ≤ pFail ∧
      ∀ seed, (call seed).work ≤
        20 * (n + 1) * (m + 1) + 40 * (n + 1) +
          C * (100 * (scalarKeyPrimitiveBound n m+1) * 13 ^ r + 3) + 10 * (C + 1) ^ 2 + 5 := by
  dsimp only
  have hc := scalarKeyQueryAtLevel_correct y hy hcap (scalarPlannerListInterpret x) r h pFail hh hp hp1 H hprec
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [countedScalarKeyQueryAtLevel_value y x hx r pFail H]
    exact hc.1
  · simp_rw [countedScalarKeyQueryAtLevel_value y x hx r pFail H]
    exact hc.2.1
  · intro seed
    exact countedScalarKeyQueryAtLevel_work (plannerStoredRows y) m
      (fun i => by simpa using hk i) x hx r pFail H seed

end ProphetSecretary.Statistics
