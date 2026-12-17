import ProphetSecretary.Statistics.ScalarKeyWorkQuery
import ProphetSecretary.Statistics.ScalarPlannerWorkQuery

/-! # Arithmetic selection of the six-sample scalar-query level -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ} {Value : Type*}

lemma countedSixSampleLevel_work [Field Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (β h : Value) (H : ∃ r : ℕ,(1/3:Value)^r≤sixSamplePrecisionRatio β h) :
    (countedSixSampleLevel β h H).2≤3*(countedSixSampleLevel β h H).1+9 := by
  rw [(countedSixSampleLevel_spec β h H).1,(countedSixSampleLevel_spec β h H).2]

/-- Actual query with arithmetic level selection. The supplied seed arrays
have the selected finite shape. The empty-state branch reads none of them. -/
def countedScalarKeyQuery [Field Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (rows : Vector (List Value) n) (x : ScalarPlannerListState n Value) (h pFail : Value)
    (Hlevel : ∃ j : ℕ, (1 / 3 : Value) ^ j ≤ sixSamplePrecisionRatio (storedScalarPlannerWeight rows x) h)
    (Hconf : ∃ j : ℕ, (1 / 4 : Value) ^ j ≤ pFail)
    (seed : Fin (confidenceCopyCount pFail Hconf) → SixSampleTree ((Fin n → Value) × (Fin n → Value))
      (countedSixSampleLevel (storedScalarPlannerWeight rows x) h Hlevel).1) : MedianCopiesResult Value :=
  let prepared := countedPlannerProbabilities rows
  let frame := countedScalarPlannerFrame (plannerProbabilityRead prepared.1) x
  if frame.1.active.isEmpty then
    { value := frame.1.emptyValue, work := prepared.2 + frame.2 + 2, copies := 0 }
  else
    let level := countedSixSampleLevel frame.1.weight h Hlevel
    let q := countedScalarKeyQueryAtLevel rows x level.1 pFail Hconf seed
    { q with work := prepared.2 + frame.2 + level.2 + q.work + 2 }

lemma countedScalarKeyQuery_value [Field Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (rows : Vector (List Value) n) (x : ScalarPlannerListState n Value) (h pFail : Value)
    (Hlevel : ∃ j : ℕ, (1 / 3 : Value) ^ j ≤ sixSamplePrecisionRatio (storedScalarPlannerWeight rows x) h)
    (Hconf : ∃ j : ℕ, (1 / 4 : Value) ^ j ≤ pFail)
    (seed : Fin (confidenceCopyCount pFail Hconf) → SixSampleTree ((Fin n → Value) × (Fin n → Value))
      (countedSixSampleLevel (storedScalarPlannerWeight rows x) h Hlevel).1) :
    (countedScalarKeyQuery rows x h pFail Hlevel Hconf seed).value =
      (countedScalarKeyQueryAtLevel rows x
        (countedSixSampleLevel (storedScalarPlannerWeight rows x) h Hlevel).1 pFail Hconf seed).value := by
  unfold countedScalarKeyQuery countedScalarKeyQueryAtLevel
  dsimp only
  split_ifs <;> rfl

/-- A bound expressed using the selected level and copy count. It includes
both the root preparation and the subsequent confidence-query work. -/
theorem countedScalarKeyQuery_work [Field Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (rows : Vector (List Value) n) (m : ℕ) (hRows : ∀ i, (rows.get i).length ≤ m)
    (x : ScalarPlannerListState n Value) (hx : scalarKeyValid x) (h pFail : Value)
    (Hlevel : ∃ j : ℕ, (1 / 3 : Value) ^ j ≤ sixSamplePrecisionRatio (storedScalarPlannerWeight rows x) h)
    (Hconf : ∃ j : ℕ, (1 / 4 : Value) ^ j ≤ pFail)
    (seed : Fin (confidenceCopyCount pFail Hconf) → SixSampleTree ((Fin n → Value) × (Fin n → Value))
      (countedSixSampleLevel (storedScalarPlannerWeight rows x) h Hlevel).1) :
    let r := (countedSixSampleLevel (storedScalarPlannerWeight rows x) h Hlevel).1
    let C := confidenceCopyCount pFail Hconf
    (countedScalarKeyQuery rows x h pFail Hlevel Hconf seed).work ≤
      40 * (n + 1) * (m + 1) + 80 * (n + 1) +
        C * (100 * (scalarKeyPrimitiveBound n m+1) * 13 ^ r + 3) + 10 * (C + 1) ^ 2 + (3 * r + 28) := by
  dsimp only
  let prepared := countedPlannerProbabilities rows
  let frame := countedScalarPlannerFrame (plannerProbabilityRead prepared.1) x
  let level := countedSixSampleLevel (storedScalarPlannerWeight rows x) h Hlevel
  have hPrep : prepared.2 ≤ 20 * (n + 1) * (m + 1) := countedPlannerProbabilities_work rows m hRows
  have hFrame : frame.2 ≤ 40 * (n + 1) :=
    countedScalarPlannerFrame_work (plannerProbabilityRead prepared.1) x hx.1
  have hLevel : level.2 ≤ 3 * level.1 + 9 := countedSixSampleLevel_work _ h Hlevel
  have hQuery := countedScalarKeyQueryAtLevel_work rows m hRows x hx level.1 pFail Hconf seed
  change _ ≤
    40 * (n + 1) * (m + 1) + 80 * (n + 1) +
      confidenceCopyCount pFail Hconf * (100 * (scalarKeyPrimitiveBound n m+1) * 13 ^ level.1 + 3) +
      10 * (confidenceCopyCount pFail Hconf + 1) ^ 2 + (3 * level.1 + 28)
  have hPrep2 : 40 * (n+1) * (m+1) = 2 * (20 * (n+1) * (m+1)) := by ring
  rw [hPrep2]
  unfold countedScalarKeyQuery
  dsimp only
  by_cases he : frame.1.active.isEmpty = true
  · change (if frame.1.active.isEmpty then _ else _ : MedianCopiesResult Value).work ≤ _
    rw [if_pos he]
    change prepared.2 + frame.2 + 2 ≤ _
    omega
  · change (if frame.1.active.isEmpty then _ else _ : MedianCopiesResult Value).work ≤ _
    rw [if_neg he]
    change prepared.2 + frame.2 + level.2 +
      (countedScalarKeyQueryAtLevel rows x level.1 pFail Hconf seed).work + 2 ≤ _
    omega

/-- Error and actual arithmetic work of the query on empirical input. The
work factor is explicit before expressing its asymptotic dependence. -/
theorem countedScalarKeyQuery_correct [∀ i, NeZero (k i)]
    (y : (i : Fin n) → Fin (k i) → ℝ) (hy : ∀ i j, 0 ≤ y i j) (hcap : ∀ i j, y i j ≤ 1)
    (m : ℕ) (hk : ∀ i, k i ≤ m) (x : ScalarPlannerListState n ℝ) (hx : scalarKeyValid x)
    (h pFail : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) (hp : pFail ∈ Ioo (0 : ℝ) (1/2))
    (Hlevel : ∃ j : ℕ, (1 / 3 : ℝ) ^ j ≤ sixSamplePrecisionRatio
      (storedScalarPlannerWeight (plannerStoredRows y) x) h)
    (Hconf : ∃ j : ℕ, (1 / 4 : ℝ) ^ j ≤ pFail) :
    let β := storedScalarPlannerWeight (plannerStoredRows y) x
    let r := (countedSixSampleLevel β h Hlevel).1
    let C := confidenceCopyCount pFail Hconf
    let call := countedScalarKeyQuery (plannerStoredRows y) x h pFail Hlevel Hconf
    Measurable (fun seed => (call seed).value) ∧
      (Measure.pi (fun _ : Fin C => sixSampleTreeLaw (independentKeySeedLaw n) r)).real
        {seed | h < |(call seed).value - scalarPlannerValue y hy (scalarPlannerListInterpret x)|} ≤ pFail ∧
      (13 : ℝ) ^ r ≤ 1728 * (β/h)^5 ∧
      (C : ℝ) < 2 * (Real.log (1/pFail) / Real.log 4) + 3 ∧
      ∀ seed, (call seed).work ≤
        40 * (n + 1) * (m + 1) + 80 * (n + 1) +
          C * (100 * (scalarKeyPrimitiveBound n m+1) * 13 ^ r + 3) + 10 * (C + 1) ^ 2 + (3 * r + 28) := by
  dsimp only
  let β := storedScalarPlannerWeight (plannerStoredRows y) x
  let r := (countedSixSampleLevel β h Hlevel).1
  have hβ : β = scalarPlannerWeight y (scalarPlannerListInterpret x).1 := storedScalarPlannerWeight_value y x hx.1
  have hb : 1 ≤ β := by rw [hβ]; exact scalarPlannerWeight_ge_one _ _
  have hp1 : pFail < 1 := hp.2.trans (by norm_num)
  have hPrec := countedSixSampleLevel_error hb hh Hlevel
  have hPrec' : (scalarPlannerWeight y (scalarPlannerListInterpret x).1)^2 * (1/3 : ℝ)^r/16 ≤ h^2/64 := by
    rw [← hβ]
    exact hPrec
  have hc := countedScalarKeyQueryAtLevel_correct y hy hcap m hk x hx r h pFail hh.1 hp.1 hp1 Hconf hPrec'
  refine ⟨?_, ?_, countedSixSampleLevel_tree_factor hb hh Hlevel,
    confidenceCopyCount_log_bound hp.1 hp1 Hconf, ?_⟩
  · simp_rw [countedScalarKeyQuery_value]
    exact hc.1
  · simp_rw [countedScalarKeyQuery_value]
    exact hc.2.1
  · intro seed
    exact countedScalarKeyQuery_work (plannerStoredRows y) m (fun i => by simpa using hk i)
      x hx h pFail Hlevel Hconf seed


end ProphetSecretary.Statistics
