import ProphetSecretary.FixedHorizon.JackpotLocal
import ProphetSecretary.FixedHorizon.CompressionLocal
import ProphetSecretary.Probability.UniformHazard

/-! # Averaging the near displacements over the sampled product policy inputs -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

lemma nearCharge_measurable {Ω : Type*} [MeasurableSpace Ω] {ρ z : ℝ}
    {x v t : Ω → ℝ} {ω : Ω → Fin N → ℝ}
    (hx : Measurable x) (hv : Measurable v) (ht : Measurable t) (hω : Measurable ω) :
    Measurable (fun q => nearCharge ρ z (x q) (v q) (t q) (ω q)) := by
  have hm := measurable_empiricalCDF (z := ω) (fun j => (measurable_pi_apply j).comp hω) ht
  exact Measurable.ite (measurableSet_le (measurable_const.sub ht)
    ((measurable_const.mul hx).div_const z))
    (measurable_const.max (((hm.sub ht).norm).sub
      (measurable_const.mul (hx.sub hv).norm))) measurable_const

lemma nearCharge_le_one {ρ z x v t : ℝ} (hN : 0 < N) (hρ : 0 < ρ)
    (ht : t ∈ Icc (0:ℝ) 1) (ω : Fin N → ℝ) :
    nearCharge ρ z x v t ω ≤ 1 := by
  unfold nearCharge
  split
  · apply max_le zero_le_one
    apply le_trans (sub_le_self _ (mul_nonneg hρ.le (abs_nonneg _)))
    exact abs_le.mpr ⟨by linarith [empiricalCDF_nonnegative ω t, ht.2],
      by linarith [empiricalCDF_le_one hN ω t,ht.1]⟩
  · exact zero_le_one

lemma nearCharge_int (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (z x v : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (nearCharge (N := N) ρ z x v t) (Instance.clocksLaw N) := by
  apply Integrable.of_bound (nearCharge_measurable measurable_const measurable_const
    measurable_const measurable_id).aestronglyMeasurable 1
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (nearCharge_nonneg _ _ _ _ _ _)]
    exact nearCharge_le_one hN hρ ht ω

lemma nearCharge_integral (hN : 0 < N) (ρ z x : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    (∫ ω, nearCharge ρ z x (v t) t ω ∂Instance.clocksLaw N) =
      nearDiscrepancy N ρ z x v t := by
  unfold nearDiscrepancy nearCharge
  by_cases ht : 1-t ≤ 2*x/z
  · simp only [if_pos ht]
    apply integral_congr_ae
    filter_upwards [Instance.clocks_mem_unitInterval (n:=N)] with ω hω
    rw [remainingMass_eq hN ω (fun i => (hω i).2),sub_sub_cancel]
    rw [show 1 - empiricalCDF ω t - (1-t) = -(empiricalCDF ω t - t) by ring,abs_neg]
  · simp [ht]

noncomputable def nearMoment (P : Instance n) (N : ℕ) (ρ z : ℝ) (i : Fin n)
    (x u : Fin n → ℝ) : ℝ :=
  ∫ ω, nearCharge ρ z (x i) (P.continuationAtArrival 1 z x u i) (u i) ω ∂Instance.clocksLaw N

lemma nearMoment_measurable (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {ρ z : ℝ} (hz : 0 < z) (i : Fin n) {Ω : Type*} [MeasurableSpace Ω]
    {x u : Ω → Fin n → ℝ} (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun q => nearMoment P N ρ z i (x q) (u q)) := by
  have hcont := P.measurable_continuationAtArrival hP zero_lt_one hz.le
     (x:=x) (u:=u) (fun j => (measurable_pi_apply j).comp hx)
       (fun j => (measurable_pi_apply j).comp hu) i
  have hm : Measurable (fun p : Ω × (Fin N → ℝ) => nearCharge ρ z (x p.1 i)
      (P.continuationAtArrival 1 z (x p.1) (u p.1) i) (u p.1 i) p.2) :=
    nearCharge_measurable
    (((measurable_pi_apply i).comp hx).comp measurable_fst) (hcont.comp measurable_fst)
    (((measurable_pi_apply i).comp hu).comp measurable_fst) measurable_snd
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma nearMoment_range (P : Instance n) (hN : 0 < N)
    {ρ z : ℝ} (hρ : 0 < ρ) (i : Fin n) (x u : Fin n → ℝ) (hu : u i ∈ Icc (0:ℝ) 1) :
    nearMoment P N ρ z i x u ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => nearCharge_nonneg _ _ _ _ _ _),?_⟩
  have h := integral_mono (nearCharge_int hN hρ z (x i) (P.continuationAtArrival 1 z x u i) hu)
    (integrable_const (1:ℝ)) (fun ω => nearCharge_le_one hN hρ hu ω)
  rwa [integral_const,probReal_univ,one_smul] at h

lemma nearMoment_integral_clocks (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hN : 0 < N) {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 < z)
    (i : Fin n) (x : Fin n → ℝ) (hx : 0 ≤ x i) :
    (∫ u, nearMoment P N ρ z i x u ∂Instance.clocksLaw n) ≤
      40*Real.pi/(ρ*z)*(2*P.totalFirstMoment/z+1)*(2*x i/z/N+1/(N:ℝ)^2) := by
  have hm : Measurable (nearMoment P N ρ z i x) :=
    nearMoment_measurable P hP hz i measurable_const measurable_id
  have hi : Integrable (nearMoment P N ρ z i x) (Instance.clocksLaw n) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [Instance.clocks_mem_unitInterval (n:=n)] with u hu
    have hh := nearMoment_range P hN (z:=z) hρ i x u (hu i)
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hh.1).trans_le hh.2)
  have hR : MeasurePreserving (fun q : (Fin n → ℝ) × ℝ => Function.update q.1 i q.2)
      ((Instance.clocksLaw n).prod Instance.uniformClock) (Instance.clocksLaw n) :=
    measurePreserving_replaceCoordinate (fun _ => Instance.uniformClock) i
  have he := integral_map (μ := (Instance.clocksLaw n).prod Instance.uniformClock)
    hR.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hR.map_eq] at he
  have hi' : Integrable (fun q : (Fin n → ℝ) × ℝ =>
      nearMoment P N ρ z i x (Function.update q.1 i q.2))
      ((Instance.clocksLaw n).prod Instance.uniformClock) := hR.integrable_comp_of_integrable hi
  rw [he,integral_prod _ hi']
  have heq (u : Fin n → ℝ) (t : ℝ) :
      nearMoment P N ρ z i x (Function.update u i t) =
        nearDiscrepancy N ρ z (x i) (outsideContinuation P z i u) t := by
    unfold nearMoment
    rw [continuationAtArrival_update,Function.update_self]
    exact nearCharge_integral hN _ _ _ _ _
  simp_rw [heq]
  rcases hx.eq_or_lt with hzero | hpos
  · have hzero' : (∫ u, ∫ t, nearDiscrepancy N ρ z (x i) (outsideContinuation P z i u) t
        ∂Instance.uniformClock ∂Instance.clocksLaw n) = 0 := by
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun u => ?_
      apply integral_eq_zero_of_ae
      filter_upwards [ProphetSecretary.Probability.uniformClock_mem_open_unit] with t ht
      simp [nearDiscrepancy, ← hzero, not_le.mpr (sub_pos.mpr ht.2)]
    rw [hzero']
    have hs : 0 ≤ P.totalFirstMoment := Finset.sum_nonneg (fun j _ => marginalMeans_nonneg P j)
    positivity
  · exact near_clock_all_outside P hP hN hz hpos hρ i

end ProphetSecretary.FixedHorizon
