import ProphetSecretary.FixedHorizon.ZeroExperiment
import ProphetSecretary.Model.LearnerConditioning

/-! # Regret at the base instance under a different training distribution

The randomly generated extra clocks belong to the learner's seed. They
are independent of the genuine online values, even when the distribution
of the training data differs from that of the online instance.
-/
open MeasureTheory
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model
variable {n N k : ℕ}

theorem simulated_training_objective (L : Learner (n+N) k) (P R : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (w c : ℝ) :
    (∫ d, (L.removeZeros.frozenRandomizedPolicy d.1 d.2).scalarObjective P w c
       ∂(R.reservoirLaw k).prod L.removeZeros.seedLaw) =
    (L.randomizedPolicy (R.appendZeros N)).simulateZeros.scalarObjective P w c := by
  letI : IsProbabilityMeasure (R.reservoirLaw k) := R.reservoirLaw_probability k
  letI : IsProbabilityMeasure L.removeZeros.seedLaw := L.removeZeros.probability
  let π := (L.randomizedPolicy (R.appendZeros N)).simulateZeros
  let μ := (R.reservoirLaw k).prod (L.seedLaw.prod (Instance.clocksLaw N))
  have hmap : MeasurePreserving L.zeroSimulationWorldMap (P.worldLaw μ) (P.worldLaw π.seedLaw) :=
    (MeasurePreserving.id P.valuesLaw).prod
      ((MeasurePreserving.id (Instance.clocksLaw n)).prod (L.zeroSimulationSeedMap_measurePreserving R))
  have hr := integral_map (μ := P.worldLaw μ) hmap.measurable.aemeasurable
    π.measurable_realizedReward.aestronglyMeasurable
  have ht := integral_map (μ := P.worldLaw μ) hmap.measurable.aemeasurable
    π.measurable_realizedDuration.aestronglyMeasurable
  rw [hmap.map_eq] at hr ht
  rw [Learner.integral_frozenScalarObjective _ _ hP,
    RandomizedPolicy.scalarObjective_eq _ _ hP, RandomizedPolicy.scalarObjective_eq π _ hP]
  congr 2
  · change (∫ ω : World n (Reservoir n k × (L.Seed × (Fin N → ℝ))),
      L.removeZeros.policy.reward ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw μ) = _
    rw [L.removeZeros_policy]
    exact hr.symm
  · change (∫ ω : World n (Reservoir n k × (L.Seed × (Fin N → ℝ))),
      L.removeZeros.policy.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw μ) = _
    rw [L.removeZeros_policy]
    exact ht.symm

theorem simulated_training_regret (L : Learner (n+N) k) (P R : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (w c : ℝ) :
    (∫ d, optimalScalarValue P w c -
       (L.removeZeros.frozenRandomizedPolicy d.1 d.2).scalarObjective P w c
       ∂(R.reservoirLaw k).prod L.removeZeros.seedLaw) =
    optimalScalarValue P w c -
      (L.randomizedPolicy (R.appendZeros N)).simulateZeros.scalarObjective P w c := by
  letI : IsProbabilityMeasure (R.reservoirLaw k) := R.reservoirLaw_probability k
  letI : IsProbabilityMeasure L.removeZeros.seedLaw := L.removeZeros.probability
  rw [integral_sub (integrable_const _) (L.removeZeros.integrable_frozenScalarObjective _ hP _ w c),
    integral_const, probReal_univ, one_smul, simulated_training_objective L P R hP]

end ProphetSecretary.FixedHorizon
