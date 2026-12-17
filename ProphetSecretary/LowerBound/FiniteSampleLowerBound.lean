import ProphetSecretary.LowerBound.FiniteDurationBayes
import ProphetSecretary.Model.FiniteCriticalDurationFamily

/-!
# The universal sample lower bound from finite critical inputs

The finite construction supplies all score and response hypotheses of
the duration-shift criterion. The resulting budget bound applies to
arbitrary adaptive sampling and admissible online policies, with
expectations over both training and online randomness.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace ProphetSecretary.LowerBound
open ProphetSecretary.Model ProphetSecretary.Probability

/-- Paper label `thm:main`. The constant is uniform over every finite
instance size and all independent nonnegative offer distributions. -/
theorem finite_sample_lower_bound :
    ∃ a ε0 : ℝ,0<a ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      ∀ k : ℕ,FeasibleBudget ε k → a/ε≤(k:ℝ) := by
  obtain ⟨sizes,P,w,g,I,b,_hI,hb,hCap,_hMean,hW,hg,hgb,hgm,hInfo,hResponse,_hRate,hCritical⟩ :=
    exists_finite_critical_duration_family
  have hw (j : ℕ) : w j∈Icc (1/8:ℝ) (1-1/8) := by
    constructor
    · exact (hW j).1
    · linarith only [(hW j).2]
  let πopt : ∀ j,RandomizedPolicy (sizes j) := fun j =>
    (P j).valuePolicy (w := w j) (c := 1-w j) ((P j).integrable_maximum_of_bounded (hCap j))
      (by linarith only [(hw j).1]) (by linarith only [(hw j).2])
  have hOpt (j : ℕ) : (πopt j).scalarObjective (P j) (w j) (1-w j)=
      optimalScalarValue (P j) (w j) (1-w j) :=
    (P j).valuePolicy_optimal ((P j).integrable_maximum_of_bounded (hCap j))
      (by linarith only [(hw j).1]) (by linarith only [(hw j).2])
  have hPositive (j : ℕ) : b≤(πopt j).expectedDurationScore (P j) (g j) := hResponse j
  exact finite_duration_bayes_lower_bound sizes P (H := 1) (I := I) (α := 1/8) (b := b)
    (by norm_num) (by norm_num) hb hCap g hg hgb hgm w hw hInfo πopt hOpt hCritical hPositive

end ProphetSecretary.LowerBound
