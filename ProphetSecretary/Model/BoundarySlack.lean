import ProphetSecretary.Model.QuantitativeBoundarySlack

/-!
# Uniform positive reward-boundary slack

The explicit finite-instance gap in `lem:boundary-slack` gives a uniform
positive constant for every fixed cap and positive benchmark floor.
-/

open MeasureTheory
open scoped NNReal
namespace ProphetSecretary.Model

theorem bounded_reward_boundary_slack (H : ℝ≥0) (mu : ℝ) (hmu : 0<mu) :
    ∃ d : ℝ, 0<d ∧ ∀ (n : ℕ) (P : Instance n),
      (∀ i, ∀ᵐ x ∂P.law i, x≤(H:ℝ)) → mu≤P.expectedMaximum →
      d≤optimalScalarValue P 1 0-optimalCompetitiveRatio*P.expectedMaximum := by
  by_cases hH : 0<(H:ℝ)
  · refine ⟨mu^2/(2^17*(H:ℝ)),by positivity,?_⟩
    intro n P hcap hM
    exact P.reward_boundary_gap_explicit hH hmu hcap hM
  · refine ⟨1,by norm_num,?_⟩
    intro n P hcap hM
    have hZero : (H:ℝ)=0 := le_antisymm (le_of_not_gt hH) H.coe_nonneg
    have hBound := P.expectedMaximum_le_of_bounded H.coe_nonneg hcap
    rw [hZero] at hBound
    exact False.elim (not_le_of_gt hmu (hM.trans hBound))

end ProphetSecretary.Model
