import ProphetSecretary.Model.ZeroSimulationProbability
import ProphetSecretary.Reach.ZeroReach

/-!
# The clock discrepancy of an actual zero-augmented policy

The policy can select an added zero. The simulator then waits until the end,
so its empirical clock fraction can only increase. This comparison is valid
for all measurable randomized policies, without a threshold restriction.
-/

open MeasureTheory Set Filter
open scoped Classical

namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

noncomputable def simulatedClockError (π : RandomizedPolicy (n+N))
    (ω : π.simulateZeros.World) : ℝ :=
  empiricalCDF ω.2.2.2 (π.simulateZeros.realizedDuration ω) -
    π.simulateZeros.realizedDuration ω

/-- Exact average reach is the expectation of the extra clocks' CDF. -/
theorem average_reach_eq_cdf (P : Instance n) (π : RandomizedPolicy (n+N)) :
    (∑ j : Fin N, π.rule.reachProbability (P.appendZeros N) π.seedLaw (Fin.natAdd n j)) / N =
    (∫ w : π.World, empiricalCDF (fun j : Fin N => w.2.1 (Fin.natAdd n j))
      (π.realizedDuration w) ∂(P.appendZeros N).worldLaw π.seedLaw) := by
  let μ := (P.appendZeros N).worldLaw π.seedLaw
  let A (j : Fin N) := {w : π.World | w.2.1 (Fin.natAdd n j) ≤ π.realizedDuration w}
  have hm (j : Fin N) : MeasurableSet (A j) :=
    measurableSet_le ((measurable_pi_apply _).comp measurable_snd.fst) π.measurable_realizedDuration
  have hi (j : Fin N) : Integrable (fun w : π.World =>
      if w.2.1 (Fin.natAdd n j) ≤ π.realizedDuration w then (1:ℝ) else 0) μ :=
    (integrable_const (1:ℝ)).indicator (hm j)
  unfold empiricalCDF
  rw [integral_div, integral_finsetSum _ (fun j _ => hi j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (integral_indicator_one (μ := μ) (hm j)).symm

theorem simulatedClockError_integrable (P : Instance n) (hN : 0 < N)
    (π : RandomizedPolicy (n+N)) :
    Integrable (simulatedClockError π) (P.worldLaw π.simulateZeros.seedLaw) := by
  refine Integrable.sub ?_ (π.simulateZeros.integrable_realizedDuration P)
  change Integrable (fun ω : World n (π.Seed × (Fin N → ℝ)) =>
    empiricalCDF ω.2.2.2 (π.simulateZeros.realizedDuration ω))
    (P.worldLaw (π.seedLaw.prod (Instance.clocksLaw N)))
  apply Integrable.of_bound (measurable_empiricalCDF
    (fun j => (measurable_pi_apply j).comp measurable_snd.snd.snd)
    π.simulateZeros.measurable_realizedDuration).aestronglyMeasurable 1
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (empiricalCDF_nonnegative _ _)]
    exact empiricalCDF_le_one hN _ _

/-- Observable-clock reduction before taking a uniform discrepancy bound. -/
theorem average_reach_sub_simulated_duration_le (P : Instance n)
    (π : RandomizedPolicy (n+N)) (hN : 0 < N) :
    (∑ j : Fin N, π.rule.reachProbability (P.appendZeros N) π.seedLaw (Fin.natAdd n j)) / N -
      π.simulateZeros.expectedDuration P ≤
      ∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw := by
  let G := fun w : π.World => empiricalCDF (fun j : Fin N => w.2.1 (Fin.natAdd n j))
      (π.realizedDuration w)
  have hmap := Instance.augmentZeroWorld_measurePreserving P π.seedLaw N
  have hg : Measurable G := measurable_empiricalCDF
    (fun j => (measurable_pi_apply _).comp measurable_snd.fst) π.measurable_realizedDuration
  have hgi : Integrable G ((P.appendZeros N).worldLaw π.seedLaw) := by
    apply Integrable.of_bound hg.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by
      unfold G
      rw [Real.norm_eq_abs, abs_of_nonneg (empiricalCDF_nonnegative _ _)]
      exact empiricalCDF_le_one hN _ _
  have he := integral_map (μ := P.worldLaw (π.seedLaw.prod (Instance.clocksLaw N))) hmap.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hmap.map_eq] at he
  have hs : Integrable (fun ω : π.simulateZeros.World =>
      empiricalCDF ω.2.2.2 (π.simulateZeros.realizedDuration ω))
      (P.worldLaw π.simulateZeros.seedLaw) := by
    have h := (simulatedClockError_integrable P hN π).add (π.simulateZeros.integrable_realizedDuration P)
    apply h.congr
    exact Eventually.of_forall fun ω => by simp [simulatedClockError]
  rw [average_reach_eq_cdf]
  change (∫ w, G w ∂(P.appendZeros N).worldLaw π.seedLaw) - _ ≤ _
  rw [he]
  unfold simulatedClockError
  rw [integral_sub hs (π.simulateZeros.integrable_realizedDuration P)]
  apply sub_le_sub _ le_rfl
  apply integral_mono (hmap.integrable_comp_of_integrable hgi) hs
  intro ω
  have htime := ZeroSimulation.stoppingTime_le_simulated π.rule ω.2.2.1 ω.1 ω.2.1 ω.2.2.2
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  simp only [Instance.augmentZeroWorld, ZeroSimulation.appendClocks,
    Fin.addCases_right]
  split_ifs with h h' <;> try norm_num
  exact h' (le_trans h htime)

end ProphetSecretary.FixedHorizon
