import ProphetSecretary.Reach.StrictComparison
import ProphetSecretary.Model.DurationThreshold
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw

/-!
# Cap-weighted strict reach

On a cap arrival, keeping that variable pending delays the actual stop
by the entire interval between the candidate and the pending stop.
Independence of its value and clock gives the cap probability times a
conditional second moment of the pending duration.
-/
open MeasureTheory Set ProbabilityTheory
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

private lemma integral_positive_pending (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    (∫ t,max (s-t) 0 ∂Instance.uniformClock)=s^2/2 := by
  have he : (fun t : ℝ => max (s-t) 0)=(fun t => s-min t s) := by
    funext t
    rcases le_total t s with h | h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
  rw [he]
  unfold Instance.uniformClock
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (by
    exact (continuous_id.min continuous_const).intervalIntegrable 0 1),
    intervalIntegral.integral_const,ProphetSecretary.Reach.integral_min_clock hs.1 hs.2]
  simp only [sub_zero,one_smul]
  ring

/-- The cap-acceptance refinement under an established pending comparison. -/
theorem Policy.strict_reach_cap_of_pending (π : Policy Seed n) (hπ : π.IsMeasurable)
    (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν] (i : Fin n) (H : ℝ)
    (hdom : ∀ (r : Seed) (x u : Fin n → ℝ), (∀ j,0≤x j) → (∀ j,u j∈Icc (0:ℝ) 1) →
      π.stoppingTime r Finset.univ x u≤π.pendingTime r x u i)
    (hcap : ∀ᵐ ω : World n Seed ∂P.worldLaw ν,
      ω.1 i=H → π.Reaches ω.2.2 ω.1 ω.2.1 i → π.action ω.2.2 Finset.univ ω.1 ω.2.1 i=true) :
    (P.law i).real {H}*(π.reachProbability P ν i)^2/2≤
      π.reachProbability P ν i-π.meanDuration P ν := by
  let μ := P.worldLaw ν
  let σ : World n Seed → ℝ := fun ω => π.pendingTime ω.2.2 ω.1 ω.2.1 i
  let τ : World n Seed → ℝ := fun ω => π.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1
  let E : Set (World n Seed) := {ω | ω.1 i=H}
  let f : World n Seed × ℝ → ℝ := fun z => if z.1∈E then max (σ z.1-z.2) 0 else 0
  have hσ : Measurable σ := π.measurable_pendingWorldTime hπ i
  have hτ : Measurable τ := π.measurable_worldTime hπ Finset.univ
  have hE : MeasurableSet E := measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const
  have hfm : Measurable f := Measurable.ite (hE.preimage measurable_fst)
    (((hσ.comp measurable_fst).sub measurable_snd).max measurable_const) measurable_const
  have hσ01 : ∀ᵐ ω ∂μ,σ ω∈Icc (0:ℝ) 1 := P.pendingTime_mem_unitInterval ν π i
  have hσI : Integrable σ μ := P.integrable_pendingTime ν π hπ i
  have hτI : Integrable τ μ := P.integrable_worldTime ν π hπ Finset.univ
  have hσ2I : Integrable (fun ω => σ ω^2) μ := by
    apply Integrable.of_bound (hσ.pow_const 2).aestronglyMeasurable 1
    filter_upwards [hσ01] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hω.1,hω.2]
  have hClock : ∀ᵐ z : World n Seed × ℝ ∂μ.prod Instance.uniformClock,z.2∈Icc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := Instance.uniformClock)).ae (ae_restrict_mem measurableSet_Icc)
  have hσProd := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := Instance.uniformClock)).ae hσ01
  have hfI : Integrable f (μ.prod Instance.uniformClock) := by
    apply Integrable.of_bound hfm.aestronglyMeasurable 1
    filter_upwards [hClock,hσProd] with z ht hs
    dsimp only [f]
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith only [hs.2,ht.1]) (by norm_num)
    · simp
  let hrep := P.replaceClock_measurePreserving ν i
  have hdI : Integrable (fun z : World n Seed × ℝ => σ z.1-τ (Instance.replaceClock i z))
      (μ.prod Instance.uniformClock) :=
    ((measurePreserving_fst : MeasurePreserving (Prod.fst : World n Seed × ℝ → World n Seed)
      (μ.prod Instance.uniformClock) μ).integrable_comp_of_integrable hσI).sub
        (hrep.integrable_comp_of_integrable hτI)
  have hle : ∀ᵐ z : World n Seed × ℝ ∂μ.prod Instance.uniformClock,
      f z≤σ z.1-τ (Instance.replaceClock i z) := by
    have hx := (measurePreserving_fst : MeasurePreserving (Prod.fst : World n Seed × ℝ → World n Seed)
      (μ.prod Instance.uniformClock) μ).quasiMeasurePreserving.ae
        ((measurePreserving_fst : MeasurePreserving (Prod.fst : World n Seed → (Fin n → ℝ)) μ P.valuesLaw).quasiMeasurePreserving.ae P.ae_nonnegative)
    have hu := (measurePreserving_fst : MeasurePreserving (Prod.fst : World n Seed × ℝ → World n Seed)
      (μ.prod Instance.uniformClock) μ).quasiMeasurePreserving.ae (P.world_clocks_mem_unitInterval ν)
    have hAcc := hrep.quasiMeasurePreserving.ae hcap
    filter_upwards [hx,hu,hClock,hAcc] with z hx hu ht hAcc
    have hu' : ∀ j,(Function.update z.1.2.1 i z.2) j∈Icc (0:ℝ) 1 := by
      intro j
      by_cases hj : j=i
      · subst j; simpa only [Function.update_self] using ht
      · simpa only [Function.update_of_ne hj] using hu j
    have hd := hdom z.1.2.2 z.1.1 (Function.update z.1.2.1 i z.2) hx hu'
    have hp := Instance.pendingTime_replaceClock π i z
    change τ (Instance.replaceClock i z)≤π.pendingTime
      (Instance.replaceClock i z).2.2 (Instance.replaceClock i z).1 (Instance.replaceClock i z).2.1 i at hd
    rw [hp] at hd
    dsimp only [f]
    split_ifs with he
    · have hs : τ (Instance.replaceClock i z)≤z.2 := by
        by_cases hReach : z.2≤τ (Instance.replaceClock i z)
        · have hr : π.Reaches (Instance.replaceClock i z).2.2 (Instance.replaceClock i z).1
              (Instance.replaceClock i z).2.1 i := by
            simpa only [Policy.Reaches,Instance.replaceClock,Function.update_self] using hReach
          have ha := hAcc he hr
          have H := π.stoppingTime_le_of_accepted (Instance.replaceClock i z).2.2 Finset.univ
            (Instance.replaceClock i z).1 (Instance.replaceClock i z).2.1 i
            ((π.mem_accepted _ _ _ _ _).mpr ⟨Finset.mem_univ _,ha⟩)
          simpa only [Instance.replaceClock,Function.update_self] using H
        · exact (lt_of_not_ge hReach).le
      exact max_le (by linarith only [hs]) (sub_nonneg.mpr hd)
    · exact sub_nonneg.mpr hd
  have hBound := integral_mono_ae hfI hdI hle
  have hInner : (∫ z,f z ∂μ.prod Instance.uniformClock)=∫ ω,if ω∈E then σ ω^2/2 else 0 ∂μ := by
    rw [integral_prod _ hfI]
    apply integral_congr_ae
    filter_upwards [hσ01] with ω hs
    dsimp only [f]
    by_cases he : ω∈E
    · simp only [he,if_true]
      exact integral_positive_pending _ hs
    · simp only [he,if_false,integral_zero]
  have hg : Measurable (fun a : ℝ => if a=H then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const
  have hInd : IndepFun (fun ω : World n Seed => σ ω^2)
      (fun ω : World n Seed => if ω∈E then (1:ℝ) else 0) μ :=
    (P.pendingTime_value_independent ν π hπ i).comp (measurable_id.pow_const 2) hg
  have hFactor := hInd.integral_fun_mul_eq_mul_integral
    hσ2I.aestronglyMeasurable (Measurable.ite hE measurable_const measurable_const).aestronglyMeasurable
  have hJ := ProphetSecretary.Reach.sq_integral_le_integral_sq μ hσI hσ2I
  rw [π.reachProbability_eq_mean_pending hπ P ν i]
  change (P.law i).real {H}*(∫ ω,σ ω ∂μ)^2/2≤(∫ ω,σ ω ∂μ)-π.meanDuration P ν
  have hRight : (∫ z,σ z.1-τ (Instance.replaceClock i z) ∂μ.prod Instance.uniformClock)=
      (∫ ω,σ ω ∂μ)-π.meanDuration P ν := by
    have hleftI : Integrable (fun z : World n Seed × ℝ => σ z.1) (μ.prod Instance.uniformClock) :=
      (measurePreserving_fst : MeasurePreserving (Prod.fst : World n Seed × ℝ → World n Seed)
        (μ.prod Instance.uniformClock) μ).integrable_comp_of_integrable hσI
    have hrightI : Integrable (fun z : World n Seed × ℝ => τ (Instance.replaceClock i z)) (μ.prod Instance.uniformClock) :=
      hrep.integrable_comp_of_integrable hτI
    rw [integral_sub hleftI hrightI]
    have h₁ : (∫ z : World n Seed × ℝ,σ z.1 ∂μ.prod Instance.uniformClock)=∫ ω,σ ω ∂μ :=
      (measurePreserving_fst : MeasurePreserving (Prod.fst : World n Seed × ℝ → World n Seed)
        (μ.prod Instance.uniformClock) μ).hasLaw.integral_comp hσ.aestronglyMeasurable
    have h₂ : (∫ z : World n Seed × ℝ,τ (Instance.replaceClock i z) ∂μ.prod Instance.uniformClock)=π.meanDuration P ν :=
      hrep.hasLaw.integral_comp hτ.aestronglyMeasurable
    rw [h₁,h₂]
  rw [hRight,hInner] at hBound
  have hMass : (∫ ω : World n Seed,if ω∈E then (1:ℝ) else 0 ∂μ)=(P.law i).real {H} := by
    have hMP := (measurePreserving_eval P.law i).comp
      (measurePreserving_fst : MeasurePreserving (Prod.fst : World n Seed → (Fin n → ℝ)) μ P.valuesLaw)
    change _=(P.law i).real {H}
    rw [show (∫ ω : World n Seed,if ω∈E then (1:ℝ) else 0 ∂μ)=μ.real E by
      simpa only [Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply] using integral_indicator_one (μ := μ) hE]
    exact hMP.measureReal_preimage (measurableSet_singleton H).nullMeasurableSet
  have hEq : (∫ ω,if ω∈E then σ ω^2/2 else 0 ∂μ)=
      (P.law i).real {H}*(∫ ω,σ ω^2 ∂μ)/2 := by
    have hp : (fun ω : World n Seed => if ω∈E then σ ω^2/2 else 0)=
        (fun ω => (σ ω^2*(if ω∈E then 1 else 0))/2) := by funext ω; split_ifs <;> simp
    rw [hp,integral_div,hFactor,hMass,mul_comm]
  rw [hEq] at hBound
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (measureReal_nonneg)) (by norm_num)).trans hBound)

/-- Paper label `upbound:strict-reach`, for the stated threshold class. -/
theorem thresholdPolicy.strict_reach_cap
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ) (hθ : MonotoneThresholds θ)
    (hπ : (thresholdPolicy θ).IsMeasurable) (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) (H : ℝ)
    (hcap : ∀ r A t,θ r A t i≤H) :
    (P.law i).real {H}*((thresholdPolicy θ).reachProbability P ν i)^2/2≤
      (thresholdPolicy θ).reachProbability P ν i-(thresholdPolicy θ).meanDuration P ν := by
  apply Policy.strict_reach_cap_of_pending _ hπ P ν i H
  · intro r x u _ _
    exact thresholdPolicy.stoppingTime_le_pendingTime θ hθ r x u i
  · filter_upwards [] with ω hi _
    change Decidable.decide (θ ω.2.2 (unseen (history Finset.univ ω.1 ω.2.1 (ω.2.1 i))) (ω.2.1 i) i≤ω.1 i)=true
    rw [hi]
    exact decide_eq_true (hcap _ _ _)

/-- The cap condition concerns the reached arrivals only, almost surely. -/
theorem thresholdPolicy.strict_reach_cap_ae
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ) (hθ : MonotoneThresholds θ)
    (hπ : (thresholdPolicy θ).IsMeasurable) (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) (H : ℝ)
    (hcap : ∀ᵐ ω : World n Seed ∂P.worldLaw ν,
      ω.1 i=H → (thresholdPolicy θ).Reaches ω.2.2 ω.1 ω.2.1 i →
      (thresholdPolicy θ).action ω.2.2 Finset.univ ω.1 ω.2.1 i=true) :
    (P.law i).real {H}*((thresholdPolicy θ).reachProbability P ν i)^2/2≤
      (thresholdPolicy θ).reachProbability P ν i-(thresholdPolicy θ).meanDuration P ν := by
  apply Policy.strict_reach_cap_of_pending _ hπ P ν i H _ hcap
  intro r x u _ _
  exact thresholdPolicy.stoppingTime_le_pendingTime θ hθ r x u i

/-- Canonical cap specialization under any independent evaluation law. -/
theorem Instance.cappedValueRule_strict_reach_cap (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0≤c)
    (H : ℝ) (P : Instance n) (i : Fin n) :
    (P.law i).real {H}*((Q.cappedValueRule (some H) w c).reachProbability P (Measure.dirac ()) i)^2/2≤
      (Q.cappedValueRule (some H) w c).reachProbability P (Measure.dirac ()) i-
      (Q.cappedValueRule (some H) w c).meanDuration P (Measure.dirac ()) := by
  apply thresholdPolicy.strict_reach_cap
    (fun _ A t j => Q.cappedValueThreshold (some H) w c A t j)
    (fun r t j A B hj hAB => Q.cappedValueThreshold_mono_of_continuation (some H)
      (Q.valueThreshold_monotone hQ hw hc r t j A B hj hAB))
    (Q.cappedValueRule_isMeasurable hQ (some H) hw.le hc) P (Measure.dirac ()) i H
  intro r A t
  exact min_le_right _ _

end ProphetSecretary.Model
