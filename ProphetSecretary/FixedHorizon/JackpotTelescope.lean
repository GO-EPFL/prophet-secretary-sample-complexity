import ProphetSecretary.FixedHorizon.JackpotPolicy
import ProphetSecretary.FixedHorizon.JackpotPath

/-!
# The actual policy discrepancy as a sum over reached original candidates

The reference may be any deterministic policy independent of the extra clocks,
in particular the optimal threshold policy of the base problem.
-/

open MeasureTheory Set Filter
open scoped Classical

namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

theorem empiricalCDF_integral_at (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ u, empiricalCDF u t ∂Instance.clocksLaw N) = t := by
  have hi (j : Fin N) : Integrable (fun u : Fin N → ℝ =>
      if u j ≤ t then (1:ℝ) else 0) (Instance.clocksLaw N) :=
    (integrable_const (1:ℝ)).indicator (measurableSet_le (measurable_pi_apply j) measurable_const)
  have he (j : Fin N) : (∫ u : Fin N → ℝ,
      if u j ≤ t then (1:ℝ) else 0 ∂Instance.clocksLaw N) = t := by
    have hp := measurePreserving_eval (fun _ : Fin N => Instance.uniformClock) j
    have hmap : (Instance.clocksLaw N).real {u | u j ≤ t} =
        Instance.uniformClock.real (Iic t) :=
      congrArg ENNReal.toReal (hp.measure_preimage measurableSet_Iic.nullMeasurableSet)
    have hset : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
    apply (integral_indicator_one (μ := Instance.clocksLaw N)
      (measurableSet_le (measurable_pi_apply j) (measurable_const (a := t)))).trans
    rw [hmap,Instance.uniformClock,measureReal_restrict_apply measurableSet_Iic,hset,
      Real.volume_real_Icc_of_le ht.1,sub_zero]
  unfold empiricalCDF
  rw [integral_div,integral_finsetSum _ (fun j _ => hi j)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')

noncomputable def referenceClockError (π : RandomizedPolicy (n+N)) (π₀ : Policy Unit n)
    (ω : π.simulateZeros.World) : ℝ :=
  let t := π₀.stoppingTime () Finset.univ ω.1 ω.2.1
  empiricalCDF ω.2.2.2 t - t

theorem referenceClockError_zero (P : Instance n) (π : RandomizedPolicy (n+N))
    (π₀ : Policy Unit n) (hπ₀ : π₀.IsMeasurable) (hN : 0 < N) :
    Integrable (referenceClockError π π₀) (P.worldLaw π.simulateZeros.seedLaw) ∧
    (∫ ω, referenceClockError π π₀ ω ∂P.worldLaw π.simulateZeros.seedLaw) = 0 := by
  let ν := π.seedLaw.prod (Instance.clocksLaw N)
  haveI hν : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let G := fun ω : World n (π.Seed × (Fin N → ℝ)) =>
    π₀.stoppingTime () Finset.univ ω.1 ω.2.1
  have hm : Measurable G := π₀.measurable_stoppingTime hπ₀ measurable_const
    (fun _ => (measurable_pi_apply _).comp measurable_fst)
    (fun _ => (measurable_pi_apply _).comp measurable_snd.fst) Finset.univ
  have hi : Integrable (referenceClockError π π₀) (P.worldLaw ν) := by
    have hF : Measurable (fun ω : World n (π.Seed × (Fin N → ℝ)) =>
      empiricalCDF ω.2.2.2 (G ω)) :=
      measurable_empiricalCDF (fun _ => (measurable_pi_apply _).comp measurable_snd.snd.snd) hm
    change Integrable (fun ω : World n (π.Seed × (Fin N → ℝ)) =>
      empiricalCDF ω.2.2.2 (G ω) - G ω) (P.worldLaw ν)
    apply Integrable.of_bound (hF.sub hm).aestronglyMeasurable 1
    filter_upwards [P.world_clocks_mem_unitInterval ν] with ω hω
    have h0 : 0 ≤ G ω := π₀.stoppingTime_nonneg () _ _ _ (fun i => (hω i).1)
    have h1 : G ω ≤ 1 := π₀.stoppingTime_le_one () _ _ _
    change ‖empiricalCDF ω.2.2.2 (G ω) - G ω‖ ≤ 1
    rw [Real.norm_eq_abs]
    have hCDF0 := empiricalCDF_nonnegative ω.2.2.2 (G ω)
    have hCDF1 := empiricalCDF_le_one hN ω.2.2.2 (G ω)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hi,?_⟩
  change (∫ ω, referenceClockError π π₀ ω ∂P.valuesLaw.prod ((Instance.clocksLaw n).prod ν)) = 0
  let F : World n (π.Seed × (Fin N → ℝ)) → ℝ :=
    fun ω => empiricalCDF ω.2.2.2 (G ω) - G ω
  change Integrable F (P.valuesLaw.prod ((Instance.clocksLaw n).prod ν)) at hi
  change (∫ ω, F ω ∂P.valuesLaw.prod ((Instance.clocksLaw n).prod ν)) = 0
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  apply integral_eq_zero_of_ae
  filter_upwards [Instance.clocks_mem_unitInterval (n := n), hx.prod_right_ae] with u hu huI
  let t := π₀.stoppingTime () Finset.univ x u
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨π₀.stoppingTime_nonneg () _ _ _ (fun i => (hu i).1),π₀.stoppingTime_le_one () _ _ _⟩
  unfold ν at huI ⊢
  rw [integral_prod _ huI]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun _ => by
    change (∫ v, empiricalCDF v t - t ∂Instance.clocksLaw N) = 0
    have hiCDF : Integrable (fun v => empiricalCDF v t) (Instance.clocksLaw N) := by
      apply Integrable.of_bound (measurable_empiricalCDF
        (fun i => measurable_pi_apply i) measurable_const).aestronglyMeasurable 1
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (empiricalCDF_nonnegative _ _)]
        exact empiricalCDF_le_one hN _ _
    rw [integral_sub hiCDF (integrable_const _),empiricalCDF_integral_at hN ht,
      integral_const,probReal_univ,one_smul,sub_self]

noncomputable def reachedClockDifference (π : RandomizedPolicy (n+N)) (π₀ : Policy Unit n)
    (ω : π.simulateZeros.World) : ℝ :=
  let f := fun t => empiricalCDF ω.2.2.2 t - t
  let u := ω.2.1
  let x := ω.1
  let a := π.simulateZeros.rule.action ω.2.2 Finset.univ x u
  let b := π₀.action () Finset.univ x u
  ∑ i, if π.simulateZeros.rule.Reaches ω.2.2 x u i then
    ((if a i then (1:ℝ) else 0) - (if b i then (1:ℝ) else 0)) *
      (f (u i) - f (afterCandidate Finset.univ u b i)) else 0

theorem average_reach_telescope (P : Instance n) (π : RandomizedPolicy (n+N))
    (π₀ : Policy Unit n) (hπ₀ : π₀.IsMeasurable) (hN : 0 < N) :
    (∑ j : Fin N, π.rule.reachProbability (P.appendZeros N) π.seedLaw (Fin.natAdd n j)) / N -
      π.simulateZeros.expectedDuration P ≤
        ∫ ω, reachedClockDifference π π₀ ω ∂P.worldLaw π.simulateZeros.seedLaw := by
  have href := referenceClockError_zero P π π₀ hπ₀ hN
  apply (average_reach_sub_simulated_duration_le P π hN).trans_eq
  rw [← sub_zero (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw),
    ← href.2, ← integral_sub (simulatedClockError_integrable P hN π) href.1]
  apply integral_congr_ae
  let ν := π.seedLaw.prod (Instance.clocksLaw N)
  change ∀ᵐ ω ∂P.worldLaw ν, _ = _
  filter_upwards [P.world_clocks_mem_unitInterval ν, P.world_clocks_distinct ν] with ω hu hinj
  exact policy_discrepancy_telescope π.simulateZeros.rule π₀ ω.2.2 () ω.1 ω.2.1
    (fun t => empiricalCDF ω.2.2.2 t - t) hinj (fun i => (hu i).2)

end ProphetSecretary.FixedHorizon
