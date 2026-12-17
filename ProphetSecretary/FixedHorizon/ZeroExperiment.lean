import ProphetSecretary.FixedHorizon.JackpotPolicy
import ProphetSecretary.Model.TrainingZeroSimulation
import ProphetSecretary.Reach.GuaranteeScalar

/-!
# The exact discrepancy term in the learner comparison

A reward guarantee forces reach at *each* padded identity. Here we keep
the actual empirical-clock error of the simulated rule in place of a
uniform deviation estimate. The comparison allows adaptive sampling.
-/

open MeasureTheory
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model
variable {n N k : ℕ}

theorem learner_clock_transfer (L : Learner (n+N) k) (P : Instance n)
    (hN : 0 < N)
    {H ρ : ℝ} (hH : 0 ≤ H) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
    (hL : L.Guarantees ρ) {w c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) :
    let π := L.randomizedPolicy (P.appendZeros N)
    ρ * (w * P.expectedMaximum + c) ≤
      (L.removeZeros.randomizedPolicy P).scalarObjective P w c +
        c * (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw) := by
  let π := L.randomizedPolicy (P.appendZeros N)
  have hp : ∀ i, ∀ᵐ x ∂(P.appendZeros N).law i, x ≤ H := by
    intro i
    induction i using Fin.addCases with
    | left j => simpa only [Instance.appendZeros, Fin.addCases_left] using hcap j
    | right j => simpa only [Instance.appendZeros, Fin.addCases_right, ae_dirac_eq,
        Filter.eventually_pure] using hH
  have hq : ρ ≤ (∑ j : Fin N, π.rule.reachProbability (P.appendZeros N)
      π.seedLaw (Fin.natAdd n j)) / N := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      L.rare_jackpot_reach hL (P.appendZeros N) hH hp (Fin.natAdd n j))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at h
    exact h
  have hclock := average_reach_sub_simulated_duration_le P π hN
  have ht : ρ ≤ π.simulateZeros.expectedDuration P +
      ∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw := by
    linarith only [hq, hclock]
  have hP := P.integrable_maximum_of_bounded hcap
  have hr := L.removeZeros.expectedReward_ge_of_guarantee (L.removeZeros_guarantees hL) P hP
  dsimp only
  rw [RandomizedPolicy.scalarObjective_eq _ _ hP, L.removeZeros_expectedDuration_eq]
  change ρ * _ ≤ w * L.removeZeros.expectedReward P +
    c * π.simulateZeros.expectedDuration P +
    c * (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw)
  nlinarith only [mul_le_mul_of_nonneg_left hr hw, mul_le_mul_of_nonneg_left ht hc]

end ProphetSecretary.FixedHorizon
