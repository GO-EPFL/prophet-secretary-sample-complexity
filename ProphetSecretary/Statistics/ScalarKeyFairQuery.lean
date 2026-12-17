import ProphetSecretary.Analysis.SixSampleSeedMap
import ProphetSecretary.Statistics.IndependentKeyFairSeed
import ProphetSecretary.Statistics.ScalarKeyRoundedQuery

/-! # Scalar independent-key estimates from bounded fair bits -/

open MeasureTheory Set
open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ}

lemma scalarKeyRoundedQuery_eq_map (y : (i : Fin n) → Fin (k i) → ℝ)
    (N : ℕ) (hN : 0 < N) (x : ScalarPlannerState n) (r : ℕ) (p : ℝ)
    (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (seed : Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeySeed n) r) :
    (scalarKeyRoundedQuery y N hN x r p H seed).value =
      (scalarKeyQueryAtLevel y x r p H
        (fun j => sixSampleTreeMap (independentKeyRoundSeed N hN) r (seed j))).value := by
  have hD : scalarKeyRoundedRecursion y N hN =
      (scalarKeyRecursion y).mapSeed (independentKeyRoundSeed N hN) := rfl
  have hE (t : SixSampleTree (IndependentKeySeed n) r) :
      (scalarKeyRoundedSingle y N hN x r t).1 =
        (scalarKeySingle y x r (sixSampleTreeMap (independentKeyRoundSeed N hN) r t)).1 := by
    simp only [scalarKeyRoundedSingle, scalarKeySingle, hD, sixSampleEstimate_mapSeed]
  by_cases he : (scalarKeyRecursion y).isEmpty x = true
  · simp only [scalarKeyRoundedQuery, scalarKeyQueryAtLevel, he, if_true]
  · simp only [scalarKeyRoundedQuery, scalarKeyQueryAtLevel, if_neg he,
      confidenceMedianCopies_value, hE]

/-- Evaluate the scalar query after decoding each supplied finite-bit seed. -/
noncomputable def scalarKeyFairQuery (y : (i : Fin n) → Fin (k i) → ℝ)
    (b : ℕ) (x : ScalarPlannerState n) (r : ℕ) (p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (bits : Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeyFairSeed n b) r) : MedianCopiesResult ℝ :=
  scalarKeyQueryAtLevel y x r p H (fun j => sixSampleTreeMap (independentKeyFairSeedReal b) r (bits j))

/-- The independent fair-bit budget for a full collection of copy trees. -/
def scalarKeyFairReads {m : ℕ} (b r : ℕ)
    (bits : Fin m → SixSampleTree (IndependentKeyFairSeed n b) r) : ℕ :=
  ∑ j : Fin m, sixSampleTreeSeedCount r (bits j) * (2*n*b)

lemma scalarKeyFairReads_le {m : ℕ} (b r : ℕ)
    (bits : Fin m → SixSampleTree (IndependentKeyFairSeed n b) r) :
    scalarKeyFairReads b r bits ≤ m * (13^r) * (2*n*b) := by
  unfold scalarKeyFairReads
  calc
    _ ≤ ∑ _j : Fin m, (13^r)*(2*n*b) := Finset.sum_le_sum (fun j _ =>
      Nat.mul_le_mul_right _ (sixSampleTreeSeedCount_le r (bits j)))
    _ = _ := by simp [Nat.mul_assoc]

variable [∀ i, NeZero (k i)]

/-- Confidence and hard bit budget for the estimator driven by actual fair
bits. The recursion level controls stochastic error and the grid controls
operator error. -/
theorem scalarKeyFairQuery_correct (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j, 0 ≤ y i j) (hcap : ∀ i j, y i j ≤ 1)
    (b : ℕ) (x : ScalarPlannerState n) (r : ℕ) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hp1 : p < 1) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (hprec : (scalarPlannerWeight y x.1)^2 * (1/3 : ℝ)^r/16 ≤ (h/2)^2 / 64)
    (hgrid : scalarPlannerWeight y x.1*(4+((n:ℝ)+1)^2)/h≤((2^b:ℕ):ℝ)) :
    let μ := sixSampleTreeLaw (independentKeyFairSeedLaw n b) r
    let Q := scalarKeyFairQuery y b x r p H
    Measurable (fun bits => (Q bits).value) ∧
      (Measure.pi (fun _ : Fin (confidenceCopyCount p H) => μ)).real
        {bits | h < |(Q bits).value - scalarPlannerValue y hy x|} ≤ p ∧
      ∀ bits, (Q bits).copies ≤ confidenceCopyCount p H ∧
        (Q bits).work ≤ confidenceCopyCount p H * (13^r+1) + 10 * (confidenceCopyCount p H+1)^2 + 2 ∧
        scalarKeyFairReads b r bits ≤ confidenceCopyCount p H * (13^r) * (2*n*b) := by
  dsimp only
  let m := confidenceCopyCount p H
  let v := scalarPlannerValue y hy x
  let μ := sixSampleTreeLaw (independentKeySeedLaw n) r
  let μb := sixSampleTreeLaw (independentKeyFairSeedLaw n b) r
  let ν := sixSampleTreeLaw (independentKeyRoundedSeedLaw n (2^b) (by positivity)) r
  let R := scalarKeyQueryAtLevel y x r p H
  let B := {seed | h < |(R seed).value-v|}
  have hi := scalarKeyQueryAtLevel_correct y hy hcap x r h p hh hp hp1 H
    (hprec.trans (by nlinarith [sq_nonneg h]))
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hi.1.sub measurable_const))
  have hr := measurePreserving_sixSampleTreeMap (measurePreserving_independentKeyRoundSeed n (2^b) (by positivity)) r
  have hb := measurePreserving_sixSampleTreeMap (measurePreserving_independentKeyFairSeedReal n b) r
  have hrπ := measurePreserving_pi (fun _ : Fin m => μ) (fun _ : Fin m => ν) (fun _ => hr)
  have hbπ := measurePreserving_pi (fun _ : Fin m => μb) (fun _ : Fin m => ν) (fun _ => hb)
  have hround := scalarKeyRoundedQuery_correct y hy hcap (2^b) (by positivity) x r h p hh hp hp1 H hprec hgrid
  refine ⟨hi.1.comp hbπ.measurable, ?_, ?_⟩
  · have hEq : (Measure.pi (fun _ : Fin m => μb)).real
        {bits | h < |(scalarKeyFairQuery y b x r p H bits).value-v|} =
        (Measure.pi (fun _ : Fin m => μ)).real
          {seed | h < |(scalarKeyRoundedQuery y (2^b) (by positivity) x r p H seed).value-v|} := by
      have hpre : {seed | h < |(scalarKeyRoundedQuery y (2^b) (by positivity) x r p H seed).value-v|} =
          (fun seed j => sixSampleTreeMap (independentKeyRoundSeed (2^b) (by positivity)) r (seed j)) ⁻¹' B := by
        ext seed
        simp only [Set.mem_setOf_eq, Set.mem_preimage, B, R, scalarKeyRoundedQuery_eq_map]
      change (Measure.pi (fun _ : Fin m => μb)).real
        ((fun bits j => sixSampleTreeMap (independentKeyFairSeedReal b) r (bits j)) ⁻¹' B) = _
      rw [hpre, Measure.real, Measure.real, ← Measure.map_apply hbπ.measurable hB, hbπ.map_eq,
        ← Measure.map_apply hrπ.measurable hB, hrπ.map_eq]
    exact hEq.le.trans hround.2.1
  · intro bits
    have hq := hi.2.2 (fun j => sixSampleTreeMap (independentKeyFairSeedReal b) r (bits j))
    exact ⟨hq.1,hq.2,scalarKeyFairReads_le b r bits⟩

end ProphetSecretary.Statistics
