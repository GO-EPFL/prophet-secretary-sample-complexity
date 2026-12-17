import ProphetSecretary.Statistics.ScalarKeyFixedPoint
import ProphetSecretary.Analysis.SixSampleConfidence

/-! # Accuracy of the empirical independent-key planner -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ} {k : Fin n → ℕ} [∀ i, NeZero (k i)]

/-- The estimate in `alg:mlmc-rate`, with the actual independent-key law. -/
theorem scalarKeyEstimate_sq_error (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (r : ℕ) (x : ScalarPlannerState n) :
    (∫ t, (sixSampleEstimate (scalarKeyRecursion y) r x t-scalarPlannerNormalizedValue y hy x)^2
      ∂sixSampleTreeLaw (independentKeySeedLaw n) r)≤(1/3:ℝ)^r/16 := by
  apply integral_sixSampleEstimate_sq_error_le _ (scalarKeyRecursion_measurable y)
    (fun x _ => scalarKeyRecursion_empty_abs_le y x) (scalarKeyRecursion_offset_abs_le y)
    (fun _ o a => scalarKeyPayoff_bounds y hcap o a) (fun _ o => scalarKeyPayoff_lipschitz y o)
    (scalarPlannerNormalizedValue y hy) (measurable_scalarPlannerNormalizedValue y hy)
    (fun x => abs_le.mpr ⟨by linarith [(scalarPlannerNormalizedValue_bounds y hy hcap x).1],
      (scalarPlannerNormalizedValue_bounds y hy hcap x).2⟩)
    (scalarPlannerNormalizedValue_empty y hy) (independentKeySeedLaw n)
    (scalarKeyNormalizedValue_fixed y hy hcap)

/-- The full tree, including unused null branches, has the hard bound in
`alg:planner-work`. -/
lemma scalarKeyEstimate_treeWork (r : ℕ) (t : SixSampleTree (IndependentKeySeed n) r) :
    sixSampleTreeWork r t≤13^r := sixSampleTreeWork_le r t

omit [∀ i, NeZero (k i)] in
lemma scalarKeyEstimate_abs_le (y : (i : Fin n) → Fin (k i) → ℝ)
    (hcap : ∀ i j,y i j≤1) (r : ℕ) (x : ScalarPlannerState n)
    (t : SixSampleTree (IndependentKeySeed n) r) :
    |sixSampleEstimate (scalarKeyRecursion y) r x t|≤4+(r:ℝ)/4 :=
  sixSampleEstimate_abs_le _ (fun x _ => scalarKeyRecursion_empty_abs_le y x)
    (scalarKeyRecursion_offset_abs_le y) (fun _ o a => scalarKeyPayoff_bounds y hcap o a) r x t

end ProphetSecretary.Statistics
