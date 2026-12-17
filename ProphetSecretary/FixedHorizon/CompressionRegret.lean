import ProphetSecretary.FixedHorizon.CompressionLocal
import ProphetSecretary.Model.SingleIdentityAfter
import ProphetSecretary.Probability.UniformHazard

/-!
# The regret of ignoring one pending extra variable
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

private theorem clock_average_two (i j : Fin n) (f : (Fin n → ℝ) → ℝ)
    (hf : Integrable f (Instance.clocksLaw n)) :
    (∫ u, f u ∂Instance.clocksLaw n) =
      ∫ u, ∫ t, ∫ v, f (Function.update (Function.update u j v) i t)
        ∂Instance.uniformClock ∂Instance.uniformClock ∂Instance.clocksLaw n := by
  let μ := Instance.clocksLaw n
  let ν := Instance.uniformClock
  let a := fun q : (Fin n → ℝ) × ℝ => Function.update q.1 j q.2
  let b := fun q : (Fin n → ℝ) × ℝ => Function.update q.1 i q.2
  have hA : MeasurePreserving a (μ.prod ν) μ :=
    measurePreserving_replaceCoordinate (fun _ : Fin n => ν) j
  have hB : MeasurePreserving b (μ.prod ν) μ :=
    measurePreserving_replaceCoordinate (fun _ : Fin n => ν) i
  let R := fun q : ((Fin n → ℝ) × ℝ) × ℝ => Function.update (Function.update q.1.1 j q.2) i q.1.2
  have hR : MeasurePreserving R ((μ.prod ν).prod ν) μ :=
    hB.comp ((hA.prod (MeasurePreserving.id ν)).comp (measurePreserving_swap_last μ ν ν))
  have hI := hR.integrable_comp_of_integrable hf
  have he := integral_map (μ := (μ.prod ν).prod ν) (φ := R)
    hR.measurable.aemeasurable (f := f) (by rw [hR.map_eq]; exact hf.aestronglyMeasurable)
  rw [hR.map_eq] at he
  exact he.trans ((integral_prod _ hI).trans (integral_prod _ hI.integral_prod_left))

private lemma integrated_pending_bound (d t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ v : ℝ, if t ≤ v then d else 0 ∂Instance.uniformClock) = d * (1-t) := by
  have he := integral_indicator_const (μ := Instance.uniformClock) d
    (measurableSet_Ici (a := t))
  rw [smul_eq_mul, Instance.uniformClock_real_Ici ht.1 ht.2, mul_comm] at he
  exact he

private lemma indicator_integrable (v : ℝ → ℝ) (hv : Measurable v) (x d : ℝ) :
    Integrable ((mergeBand v x d).indicator (fun t => d * (1-t))) Instance.uniformClock := by
  apply Integrable.indicator _ (measurableSet_mergeBand hv _ _)
  have hid : Integrable id Instance.uniformClock := by
    apply Integrable.of_bound aestronglyMeasurable_id 1
    filter_upwards [ProphetSecretary.Probability.uniformClock_mem_open_unit] with t ht
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2.le
  exact ((integrable_const (1 : ℝ)).sub hid).const_mul d

private lemma band_integrable_in_clocks (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z d : ℝ} (hz : 0 < z) (hd : 0 ≤ d) (i : Fin n) (a : ℝ) :
    Integrable (fun u => ∫ t, (mergeBand (outsideContinuation Q z i u) a d).indicator
      (fun t => d * (1-t)) t ∂Instance.uniformClock) (Instance.clocksLaw n) := by
  let F := fun y : (Fin n → ℝ) × ℝ =>
    (mergeBand (outsideContinuation Q z i y.1) a d).indicator (fun t => d * (1-t)) y.2
  have hMeas : Measurable F := by
    have hv : Measurable (fun y : (Fin n → ℝ) × ℝ => outsideContinuation Q z i y.1 y.2) := by
      have h := Q.measurable_continuationAtArrival hQ zero_lt_one hz.le
        (x := fun _ : (Fin n → ℝ) × ℝ => fun _ => 0)
        (u := fun y => Function.update y.1 i y.2) (fun _ => measurable_const)
        (fun k => by fun_prop) i
      simp only [continuationAtArrival_update] at h
      exact h
    have hset : MeasurableSet {y : (Fin n → ℝ) × ℝ |
        y.2 ∈ mergeBand (outsideContinuation Q z i y.1) a d} :=
      (measurableSet_Icc.preimage measurable_snd).inter (measurableSet_Icc.preimage hv)
    exact Measurable.ite hset (measurable_const.mul (measurable_const.sub measurable_snd)) measurable_const
  have hI : Integrable F ((Instance.clocksLaw n).prod Instance.uniformClock) := by
    apply Integrable.of_bound hMeas.aestronglyMeasurable d
    apply Eventually.of_forall
    intro y
    by_cases hy : y.2 ∈ mergeBand (outsideContinuation Q z i y.1) a d
    · rw [show F y = d*(1-y.2) from Set.indicator_of_mem hy _, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hd (sub_nonneg.mpr hy.1.2))]
      exact mul_le_of_le_one_right hd (sub_le_self _ hy.1.1)
    · simpa only [F, Set.indicator_of_notMem hy, norm_zero] using hd
  exact hI.integral_prod_left

set_option maxHeartbeats 1000000 in
lemma AddsOne.loss_integral_clocks {Q P : Instance n} {j : Fin n} {d : ℝ}
    (h : AddsOne Q P j d) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0 < z)
    (i : Fin n) (x : Fin n → ℝ) (hx : 0 ≤ x i)
    (hf : Integrable (fun u => (Q.valuePolicy hQ zero_le_one hz.le).rule.arrivalBellmanLoss
      P 1 z () x u i) (Instance.clocksLaw n)) :
    (∫ u, (Q.valuePolicy hQ zero_le_one hz.le).rule.arrivalBellmanLoss P 1 z () x u i
      ∂Instance.clocksLaw n) ≤ (2*d^2/z^2)*(2*Q.totalFirstMoment/z+1)*x i := by
  let f := fun u => (Q.valuePolicy hQ zero_le_one hz.le).rule.arrivalBellmanLoss P 1 z () x u i
  have h0 (u) : 0 ≤ f u := Policy.arrivalBellmanLoss_nonnegative _ _ _ _ _ _ _ _
  rw [clock_average_two i j f hf]
  have hb : (∫ u, ∫ t, ∫ v, f (Function.update (Function.update u j v) i t)
      ∂Instance.uniformClock ∂Instance.uniformClock ∂Instance.clocksLaw n) ≤
      ∫ u, ∫ t, (mergeBand (outsideContinuation Q z i u) (x i) d).indicator
      (fun t => d*(1-t)) t ∂Instance.uniformClock ∂Instance.clocksLaw n := by
    refine integral_mono_of_nonneg ?_ (band_integrable_in_clocks Q hQ hz h.nonnegative i (x i)) ?_
    · exact Eventually.of_forall fun _ => integral_nonneg fun _ => integral_nonneg fun _ => h0 _
    · filter_upwards with u
      refine integral_mono_of_nonneg ?_ (indicator_integrable _
        (measurable_outsideContinuation Q hQ hz i u) _ _) ?_
      · exact Eventually.of_forall fun _ => integral_nonneg fun _ => h0 _
      · filter_upwards [ProphetSecretary.Probability.uniformClock_mem_open_unit] with t ht
        have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        by_cases hmem : t ∈ mergeBand (outsideContinuation Q z i u) (x i) d
        · rw [Set.indicator_of_mem hmem, ← integrated_pending_bound d t ht']
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => h0 _) ?_ ?_
          · exact (integrable_const d : Integrable (fun _ => d) Instance.uniformClock).indicator
              (measurableSet_Ici (a := t))
          · filter_upwards with v
            have he := h.local_loss hQ hP hz i x u ht' v
            rw [Set.indicator_of_mem hmem] at he
            exact he
        · rw [Set.indicator_of_notMem hmem]
          apply le_of_eq
          apply integral_eq_zero_of_ae
          filter_upwards with v
          have he := h.local_loss hQ hP hz i x u ht' v
          rw [Set.indicator_of_notMem hmem] at he
          exact le_antisymm he (h0 _)
  apply hb.trans
  rcases hx.eq_or_lt with he | hpos
  · rw [← he, mul_zero]
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards with u
    apply integral_eq_zero_of_ae
    filter_upwards [ProphetSecretary.Probability.uniformClock_mem_open_unit] with t ht
    apply Set.indicator_of_notMem
    intro hm
    have hbound := (outsideContinuation_floor Q hQ hz i u t hm.1).trans hm.2.2
    exact (not_lt_of_ge hbound) (mul_pos hz (sub_pos.mpr ht.2))
  · exact expected_outside_band Q hQ hz h.nonnegative hpos i

/-- A new independent marginal of mean d changes the value of optimizing
the thresholds of all the old observations by at most quadratic order in d.
The comparison policy still accepts the new value above its own optimal
threshold whenever it arrives. -/
theorem AddsOne.regret {Q P : Instance n} {j : Fin n} {d : ℝ}
    (h : AddsOne Q P j d) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0 < z) :
    optimalScalarValue P 1 z - (Q.valuePolicy hQ zero_le_one hz.le).scalarObjective P 1 z ≤
      (2*d^2/z^2)*(2*Q.totalFirstMoment/z+1)*P.totalFirstMoment := by
  let π := Q.valuePolicy hQ zero_le_one hz.le
  let rule : Policy Unit n := π.rule
  let μ := Instance.clocksLaw n
  let ν := Measure.dirac ()
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let C := (2*d^2/z^2)*(2*Q.totalFirstMoment/z+1)
  apply (π.scalarRegret_le_sum_arrivalLoss P hP zero_lt_one hz.le).trans
  change (∑ i, ∫ ω : World n Unit, rule.arrivalBellmanLoss P 1 z ω.2.2 ω.1 ω.2.1 i
    ∂P.worldLaw ν) ≤ C * ∑ i, marginalMeans P i
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let f : World n Unit → ℝ := fun ω => rule.arrivalBellmanLoss P 1 z ω.2.2 ω.1 ω.2.1 i
  have hI : Integrable f (P.worldLaw ν) :=
    rule.integrable_arrivalBellmanLoss (Q.valueThreshold_policy_isMeasurable hQ zero_le_one hz.le)
      P hP (Measure.dirac ()) zero_lt_one hz.le i
  have hmap : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1, p.2, ()))
      (P.valuesLaw.prod μ) (P.worldLaw ν) := by
    have hg : MeasurePreserving (fun u => (u, ())) μ (μ.prod ν) :=
      ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac ()).symm⟩
    exact (MeasurePreserving.id P.valuesLaw).prod hg
  have he := integral_map (μ := P.valuesLaw.prod μ) hmap.measurable.aemeasurable
    (f := f) (by rw [hmap.map_eq]; exact hI.aestronglyMeasurable)
  rw [hmap.map_eq] at he
  have hif : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => f (p.1, p.2, ()))
      (P.valuesLaw.prod μ) := hmap.integrable_comp_of_integrable hI
  apply he.trans_le
  rw [integral_prod _ hif]
  change (∫ x, ∫ u, rule.arrivalBellmanLoss P 1 z () x u i ∂μ ∂P.valuesLaw) ≤
    C * ∫ x, x ∂P.law i
  rw [← P.integral_coordinate i, ← integral_const_mul]
  apply integral_mono_ae hif.integral_prod_left
    ((P.integrable_coordinate_of_maximum hP i).const_mul C)
  filter_upwards [P.ae_nonnegative, hif.prod_right_ae] with x hx hxi
  exact h.loss_integral_clocks hQ hP hz i x (hx i) hxi

end ProphetSecretary.FixedHorizon
