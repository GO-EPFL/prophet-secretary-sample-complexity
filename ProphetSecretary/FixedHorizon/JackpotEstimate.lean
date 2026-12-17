import ProphetSecretary.FixedHorizon.JackpotExpected
import ProphetSecretary.FixedHorizon.JackpotMean

/-!
# Empirical-clock discrepancy with a regret allowance

The proof uses two elementary fourth-moment comparisons and the fact that
the number of original identities after grouping is at most the number of
added clocks. The policy uses its actual history, including every added zero.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

lemma unit_clocks_regular (n : ℕ) :
    ∀ᵐ u ∂Instance.clocksLaw n, Function.Injective u ∧ ∀ i, u i ∈ Ico (0:ℝ) 1 := by
  have hne : ∀ᵐ u ∂Instance.clocksLaw n, ∀ i, u i ≠ 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n =>
      Instance.uniformClock) i).quasiMeasurePreserving.ae (Instance.uniformClock.ae_ne 1)
  filter_upwards [Instance.clocks_mem_unitInterval (n:=n),Instance.clocks_pairwise_distinct,
    hne] with u hu hi hx
  exact ⟨hi,fun i => ⟨(hu i).1,lt_of_le_of_ne (hu i).2 (hx i)⟩⟩

set_option maxHeartbeats 1000000 in
theorem clockCost_integral_le (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (π : RandomizedPolicy (n+N)) (hN : 0 < N) (hn : n ≤ N)
    {ρ z d : ℝ} (hz : 0 < z) (hρ : 0 < ρ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hd : 4*d ≤ ρ*z)
    (hI : Integrable (clockCost P π (P.valuePolicy hP zero_le_one hz.le).rule ρ z)
      (P.worldLaw (π.seedLaw.prod (Instance.clocksLaw N)))) :
    (∫ ω, clockCost P π (P.valuePolicy hP zero_le_one hz.le).rule ρ z ω
      ∂P.worldLaw (π.seedLaw.prod (Instance.clocksLaw N))) ≤
      (nearConstant P ρ z + 8*Real.pi/d^5)/N := by
  let F := clockCost P π (P.valuePolicy hP zero_le_one hz.le).rule ρ z
  let μ := P.valuesLaw
  let ν := Instance.clocksLaw n
  let η := π.seedLaw.prod (Instance.clocksLaw N)
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  haveI : IsProbabilityMeasure η := by unfold η; infer_instance
  let R := fun q => (∑ i, nearMean P N ρ z i q) + 8*Real.pi/d^5/N
  have hS := integrable_finsetSum Finset.univ (fun i _ => nearMean_integrable P hP hN hρ hz i)
  have hR : Integrable R (μ.prod ν) := hS.add (integrable_const _)
  have hRint : (∫ q, R q ∂μ.prod ν) ≤ (nearConstant P ρ z + 8*Real.pi/d^5)/N := by
    unfold R
    rw [integral_add hS (integrable_const _),integral_const,probReal_univ,one_smul,add_div]
    exact add_le_add (nearMean_sum P hP hN hn hρ hz) le_rfl
  apply le_trans _ hRint
  change Integrable F (μ.prod (ν.prod η)) at hI
  change (∫ ω, F ω ∂μ.prod (ν.prod η)) ≤ _
  rw [integral_prod _ hI, integral_prod _ hR]
  apply integral_mono_ae hI.integral_prod_left hR.integral_prod_left
  filter_upwards [hI.prod_right_ae, hR.prod_right_ae] with x hfx hrx
  rw [integral_prod _ hfx]
  apply integral_mono_ae hfx.integral_prod_left hrx
  filter_upwards [unit_clocks_regular n,hfx.prod_right_ae] with u hu hfu
  change (∫ y, F (x,u,y) ∂π.seedLaw.prod (Instance.clocksLaw N)) ≤ R (x,u)
  change Integrable (fun y => F (x,u,y)) (π.seedLaw.prod (Instance.clocksLaw N)) at hfu
  rw [integral_prod _ hfu]
  apply le_trans _ (show (∫ _r, R (x,u) ∂π.seedLaw) ≤ R (x,u) by simp)
  apply integral_mono_ae hfu.integral_prod_left (integrable_const _)
  filter_upwards [hfu.prod_right_ae] with r hr
  exact clockCost_average P hP π r x u hN hu.1 hu.2 hz hρ hd0 hd1 hd hr

set_option maxHeartbeats 1000000 in
theorem simulatedClockError_le (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (π : RandomizedPolicy (n+N)) (hN : 0 < N) (hn : n ≤ N)
    {ρ z d : ℝ} (hz : 0 < z) (hρ : 0 < ρ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hd : 4*d ≤ ρ*z) :
    (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw) ≤
      ρ * (optimalScalarValue P 1 z - π.simulateZeros.scalarObjective P 1 z) +
        (40*Real.pi/(ρ*z) * (2*P.totalFirstMoment/z+1)^2 + 8*Real.pi/d^5)/N := by
  let π₀ : Policy Unit n := (P.valuePolicy hP zero_le_one hz.le).rule
  have hπ₀ : π₀.IsMeasurable := P.valueThreshold_policy_isMeasurable hP zero_le_one hz.le
  have href := referenceClockError_zero P π π₀ hπ₀ hN
  let ν := π.seedLaw.prod (Instance.clocksLaw N)
  haveI hν : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let R : Policy (π.Seed × (Fin N → ℝ)) n := π.simulateZeros.rule
  let B := fun ω : World n (π.Seed × (Fin N → ℝ)) =>
    π.simulateZeros.rule.reachedBellmanLoss P 1 z ω.2.2 ω.1 ω.2.1
  have hB : Integrable B (P.worldLaw ν) :=
    @Policy.integrable_reachedBellmanLoss n (π.Seed × (Fin N → ℝ)) _
      R π.simulateZeros.measurable_rule P hP ν hν 1 z zero_lt_one hz.le
  let S := fun ω : World n (π.Seed × (Fin N → ℝ)) => simulatedClockError π ω
  let T := fun ω : World n (π.Seed × (Fin N → ℝ)) => referenceClockError π π₀ ω
  have hS : Integrable S (P.worldLaw ν) :=
    simulatedClockError_integrable P hN π
  have hT : Integrable T (P.worldLaw ν) := href.1
  have hI : Integrable (clockCost P π π₀ ρ z) (P.worldLaw ν) :=
    (hS.sub hT).sub (hB.const_mul ρ)
  have h := clockCost_integral_le P hP π hN hn hz hρ hd0 hd1 hd hI
  change (∫ ω, (S ω - T ω) -
      ρ * B ω ∂P.worldLaw ν) ≤ _ at h
  rw [integral_sub (f := fun ω => S ω - T ω)
    (hS.sub hT) (hB.const_mul ρ),integral_sub hS hT,integral_const_mul] at h
  have hzero : (∫ ω, T ω ∂P.worldLaw ν) = 0 := href.2
  rw [hzero,sub_zero] at h
  rw [π.simulateZeros.bellman_performanceDifference P hP zero_lt_one hz.le,add_comm]
  exact sub_le_iff_le_add.mp h

end ProphetSecretary.FixedHorizon
