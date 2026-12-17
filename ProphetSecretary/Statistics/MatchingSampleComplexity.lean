import ProphetSecretary.Statistics.DiscreteFairGlobalUpper
import ProphetSecretary.Statistics.MatchingSampleBounds
import ProphetSecretary.LowerBound.FiniteSampleLowerBound

/-!
# Matching sample complexity at the optimal global ratio

The concrete shared-pilot learner supplies the feasible upper budgets.
The finite duration-shift experiment supplies the lower bound against
all adaptive learners. The extended-natural minimum is finite before
its real-valued right-neighborhood Theta statement is derived.
-/

open Set Filter
open scoped Topology
namespace ProphetSecretary.Statistics
open ProphetSecretary.Model

private theorem concrete_sharedPilot_feasible_upper :
    ∃ A ε0 : ℝ,0<A ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      ∃ k : ℕ,FeasibleBudget ε k ∧ (k:ℝ)≤A/ε := by
  obtain ⟨K,hK,hUpper⟩ := SharedPilot.fair_epsilon_sample_upper
  refine ⟨K+1,1,by linarith,by norm_num,?_⟩
  intro ε hε
  have h := hUpper ε hε.1
  exact ⟨Nat.ceil (K/ε),h.1,h.2.2 hε.2⟩

/-- Paper label `thm:theta-main`: explicit matching hard sample-budget
constants, uniform over arbitrary finite independent instances. -/
theorem matching_sample_complexity_bounds :
    ∃ a A ε0 : ℝ,0<a ∧ 0<A ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      sampleComplexity ε<⊤ ∧ a/ε≤((sampleComplexity ε).toNat:ℝ) ∧
        ((sampleComplexity ε).toNat:ℝ)≤A/ε :=
  sampleComplexity_bounds_of_matching_feasible LowerBound.finite_sample_lower_bound concrete_sharedPilot_feasible_upper

/-- The matching sample order, after the explicit feasible-budget bounds. -/
theorem matching_sample_complexity_theta :
    (fun ε : ℝ => ((sampleComplexity ε).toNat:ℝ))=Θ[𝓝[>] (0:ℝ)] (fun ε => 1/ε) :=
  sampleComplexity_theta_of_matching_feasible LowerBound.finite_sample_lower_bound concrete_sharedPilot_feasible_upper

end ProphetSecretary.Statistics
