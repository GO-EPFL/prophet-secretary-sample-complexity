import ProphetSecretary.Statistics.BinaryKeyQuery
import ProphetSecretary.Statistics.BinaryScalarPlannerGuarantee

/-! # Guarantees of the binary independent-key scalar planner -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ}

lemma countedBinaryKeyQueryAtLevel_real_value
    (y : (i : Fin n) → Fin (k i) → BinaryRational)
    (x : ScalarPlannerListState n BinaryRational) (hx : scalarKeyValid x) (b r : ℕ) (p : ℚ)
    (Hq : ∃ j : ℕ,(1/4:ℚ)^j≤p) (Hr : ∃ j : ℕ,(1/4:ℝ)^j≤(p:ℝ))
    (bits : Fin (confidenceCopyCount p Hq) → SixSampleTree (IndependentKeyFairSeed n b) r) :
    (((countedBinaryKeyQueryAtLevel (plannerStoredRows y) x b r (countedConfidenceLevel p Hq).1 bits).value.value:ℚ):ℝ)=
      (scalarKeyFairQuery (fun i j => ((y i j).value:ℝ)) b
        (scalarPlannerListInterpret (x.1,((x.2.1.value:ℝ),(x.2.2.value:ℝ)))) r (p:ℝ) Hr
        (fun j => bits (Fin.cast (confidenceCopyCount_ratCast p Hq Hr) j))).value := by
  rw [countedBinaryKeyQueryAtLevel_value,plannerStoredRows_valueMap]
  exact countedRationalKeyFairQueryAtLevel_value (fun i j => (y i j).value)
    (scalarPlannerStateValueMap BinaryRational.value x) hx r p Hq Hr b bits

/-- The finite-bit estimator at a prescribed precision and level.
The two numerical inequalities respectively control stochastic and grid error. -/
theorem countedBinaryKeyQueryAtLevel_correct [∀ i, NeZero (k i)]
    (y : (i : Fin n) → Fin (k i) → BinaryRational)
    (hy : ∀ i j, 0 ≤ ((y i j).value : ℝ)) (hcap : ∀ i j, ((y i j).value : ℝ) ≤ 1)
    (x : ScalarPlannerListState n BinaryRational) (hx : scalarKeyValid x) (b r : ℕ)
    (h : ℝ) (p : ℚ) (hh : 0 < h) (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (H : ∃ j : ℕ, (1/4 : ℚ)^j ≤ p)
    (hprec : (scalarPlannerWeight (fun i j => ((y i j).value : ℝ)) x.1.toFinset)^2 *
      (1/3 : ℝ)^r/16 ≤ (h/2)^2/64)
    (hgrid : scalarPlannerWeight (fun i j => ((y i j).value : ℝ)) x.1.toFinset *
      (4+((n:ℝ)+1)^2)/h≤((2^b:ℕ):ℝ))
    (m Y M U Z : ℕ) (hk : ∀ i, k i ≤ m) (hm : m ≤ 2^M)
    (hY : ∀ i j, RationalHeight (y i j).value Y)
    (hu : RationalHeight x.2.1.value U) (hz : RationalHeight x.2.2.value Z) (hZ : 2 ≤ Z) :
    let C := confidenceCopyCount p H
    let μ := Measure.pi (fun _ : Fin C => sixSampleTreeLaw (independentKeyFairSeedLaw n b) r)
    let Q := countedBinaryKeyQueryAtLevel (plannerStoredRows y) x b r (countedConfidenceLevel p H).1
    let v := scalarPlannerValue (fun i j => ((y i j).value : ℝ)) hy
      (scalarPlannerListInterpret (x.1, (((x.2.1.value : ℚ) : ℝ), ((x.2.2.value : ℚ) : ℝ))))
    Measurable (fun seed => ((Q seed).value.value : ℝ)) ∧
      μ.real {seed | h < |((Q seed).value.value : ℝ)-v|} ≤ (p : ℝ) ∧
      ∀ seed, (Q seed).work ≤ binaryKeyQueryWorkBound n m Y M U Z b r (countedConfidenceLevel p H).1 ∧
        scalarKeyFairReads b r seed ≤ C*(13^r)*(2*n*b) := by
  dsimp only
  let y' := fun i j => (y i j).value
  let x' := scalarPlannerStateValueMap BinaryRational.value x
  have he (seed : Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeyFairSeed n b) r) :
      (countedBinaryKeyQueryAtLevel (plannerStoredRows y) x b r (countedConfidenceLevel p H).1 seed).value.value =
        (countedRationalKeyFairQueryAtLevel (plannerStoredRows y') x' r p H b seed).value := by
    rw [countedBinaryKeyQueryAtLevel_value,plannerStoredRows_valueMap]
  have hc := countedRationalKeyFairQueryAtLevel_correct y' hy hcap x' hx r h p hh hp hp1 H b hprec hgrid
  refine ⟨?_, ?_, fun seed => ⟨?_, scalarKeyFairReads_le b r seed⟩⟩
  · simp_rw [he]
    exact hc.1
  · simp_rw [he]
    exact hc.2
  · apply countedBinaryKeyQueryAtLevel_work _ x b r _ r m Y M U Z seed le_rfl hm _ _ hx.1 hu hz hZ
    · intro i
      simpa only [plannerStoredRows_get,List.length_ofFn] using hk i
    · intro i a ha
      rw [plannerStoredRows_get] at ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact hY i j

end ProphetSecretary.Statistics
