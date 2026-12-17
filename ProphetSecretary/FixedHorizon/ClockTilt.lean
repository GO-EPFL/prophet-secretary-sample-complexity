import ProphetSecretary.FixedHorizon.JackpotPolicy
import ProphetSecretary.Probability.LikelihoodRemainder
import ProphetSecretary.Probability.CauchySchwarz
import ProphetSecretary.Reach.ClockDiscrepancy

/-! # Transfer the extra-clock discrepancy to a tilted online distribution

First integrate out the clocks and private randomness for a fixed value
profile. The conditional expectation has size at most 20 / sqrt N,
including for policies that adapt to the extra clocks.
-/
open MeasureTheory Set Filter
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Probability ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

noncomputable def clockBias (π : RandomizedPolicy (n+N)) (x : Fin n → ℝ) : ℝ :=
  ∫ y, simulatedClockError π (x,y) ∂(Instance.clocksLaw n).prod π.simulateZeros.seedLaw

lemma clockBias_measurable (π : RandomizedPolicy (n+N)) : Measurable (clockBias π) := by
  have hm : Measurable (simulatedClockError π) :=
    (measurable_empiricalCDF (fun j => (measurable_pi_apply j).comp measurable_snd.snd.snd)
      π.simulateZeros.measurable_realizedDuration).sub π.simulateZeros.measurable_realizedDuration
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma clockBias_integral (π : RandomizedPolicy (n+N)) (P : Instance n) (hN : 0 < N) :
    (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw) =
      ∫ x, clockBias π x ∂P.valuesLaw :=
  integral_prod _ (simulatedClockError_integrable P hN π)

lemma clockBias_abs (π : RandomizedPolicy (n+N)) (hN : 0 < N) (x : Fin n → ℝ) :
    |clockBias π x| ≤ 20 / Real.sqrt (N:ℝ) := by
  let ν := (Instance.clocksLaw n).prod (π.seedLaw.prod (Instance.clocksLaw N))
  let f := fun y : (Fin n → ℝ) × π.Seed × (Fin N → ℝ) => discrepancy y.2.2
  have hp : MeasurePreserving (fun y : (Fin n → ℝ) × π.Seed × (Fin N → ℝ) => y.2.2)
      ν (Instance.clocksLaw N) := measurePreserving_snd.comp measurePreserving_snd
  have ho : MeasurePreserving (fun y : (Fin n → ℝ) × π.Seed × (Fin N → ℝ) => y.1)
      ν (Instance.clocksLaw n) := measurePreserving_fst
  have hi : Integrable f ν :=
    integrable_discrepancy ν (fun i => (measurable_pi_apply _).comp hp.measurable)
  have hb : ∀ᵐ y ∂ν, ‖simulatedClockError π (x,y)‖ ≤ f y := by
    filter_upwards [ho.quasiMeasurePreserving.ae Instance.clocks_mem_unitInterval] with y hy
    rw [Real.norm_eq_abs]
    exact abs_empiricalCDF_sub_le hN y.2.2
      (π.simulateZeros.rule.stoppingTime_nonneg y.2 Finset.univ x y.1 (fun i => (hy i).1))
      (π.simulateZeros.rule.stoppingTime_le_one _ _ _ _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi hb).trans ?_
  have h := integral_map (μ := ν) hp.measurable.aemeasurable
    (measurable_discrepancy (fun i => measurable_pi_apply i)).aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm.le.trans (expected_uniform_discrepancy_le N hN)

theorem clockBias_tilt (P : Instance n) (π : RandomizedPolicy (n+N)) (hN : 0 < N)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
    (hm : ∀ i, ∫ x, h i x ∂P.law i = 0) {θ : ℝ} (hθ : |θ| ≤ 1/4) :
    |(∫ ω, simulatedClockError π ω ∂(P.likelihoodTilt h hh hb hm θ hθ).worldLaw π.simulateZeros.seedLaw) -
      (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw)| ≤
    (20 / Real.sqrt (N:ℝ)) * (|θ| * Real.sqrt (information P.law h) +
      2 * θ^2 * information P.law h) := by
  let D := 20 / Real.sqrt (N:ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hF := clockBias_measurable π
  have hFb : ∀ᵐ x ∂Measure.pi P.law, |clockBias π x| ≤ D :=
    Eventually.of_forall (clockBias_abs π hN)
  have hT := fixedPayoff_law_taylor_bound P.law h hh hb hm _ hF hD hFb hθ
  have hS : MemLp (completeScore h) 2 (Measure.pi P.law) :=
    (memLp_two_iff_integrable_sq (measurable_completeScore hh).aestronglyMeasurable).mpr
      (completeScore_integrable_pow P.law h hh hb 2)
  have hF2 := MemLp.of_bound (p := 2) hF.aestronglyMeasurable D
    (by simpa only [Real.norm_eq_abs] using hFb)
  have hsecond : (∫ x, clockBias π x ^ 2 ∂Measure.pi P.law) ≤ D^2 := by
    have hInt := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF2
    have hle := integral_mono_ae hInt (integrable_const (D^2)) (hFb.mono fun x hx => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hD).mpr hx)
    simpa using hle
  have hscore := abs_integral_mul_le_sqrt_sq _ hF2 hS
  rw [completeScore_secondMoment P.law h hh hb hm] at hscore
  have hs := hscore.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hsecond).trans_eq (Real.sqrt_sq hD)) (Real.sqrt_nonneg _))
  rw [clockBias_integral π _ hN, clockBias_integral π _ hN]
  change |(∫ x, clockBias π x ∂productTiltLaw P.law h θ) -
    (∫ x, clockBias π x ∂Measure.pi P.law)| ≤ D * _
  refine (abs_le.mpr ?_)
  have hprod := mul_le_mul_of_nonneg_left hs (abs_nonneg θ)
  rw [← abs_mul] at hprod
  constructor <;> linarith only [(abs_le.mp hT).1, (abs_le.mp hT).2,
    (abs_le.mp hprod).1, (abs_le.mp hprod).2]

end ProphetSecretary.FixedHorizon
