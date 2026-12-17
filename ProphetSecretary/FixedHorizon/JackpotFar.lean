import ProphetSecretary.FixedHorizon.JackpotKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A far-zone estimate from a fourth moment at deterministic times

An unusually small count at a possibly data-dependent time forces a smaller
deficit throughout an interval of comparable length. Integrate its probability
over the unit interval to avoid a logarithmic loss in the horizon.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.FixedHorizon

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A one-sided multiplicative deficit has a probability bound integrable
in the scaled time. No restriction is imposed on the dependence across times. -/
theorem jackpot_fixed_deficit (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {d u N : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u) (hN : 0 < N)
    (hi : Integrable (fun ω => (X ω - u)^4) μ)
    (h4 : (∫ ω, (X ω - u)^4 ∂μ) ≤ u/N^3 + 3*u^2/N^2) :
    μ.real {ω | X ω ≤ (1-d)*u} ≤ 8 / d^4 * (1 + (N*u)^2)⁻¹ := by
  let E := {ω | X ω ≤ (1-d)*u}
  have hm : MeasurableSet E := measurableSet_le hX measurable_const
  have hp : 0 < 1 + (N*u)^2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp, le_div_iff₀ (by positivity : 0 < d^4)]
  change μ.real E * (1 + (N*u)^2) * d^4 ≤ 8
  by_cases hbig : 1 ≤ N*u
  · have hu' : 0 < u := by
      by_contra! h
      nlinarith only [hbig, mul_nonpos_of_nonneg_of_nonpos hN.le h]
    have hmark : μ.real E * (d*u)^4 ≤ u/N^3 + 3*u^2/N^2 := by
      have hh := integral_mono ((integrable_const ((d*u)^4)).indicator hm) hi (by
        intro ω
        by_cases h : ω ∈ E
        · rw [Set.indicator_of_mem h]
          change X ω ≤ (1-d)*u at h
          have ht : d*u ≤ |X ω-u| := by nlinarith only [h,neg_le_abs (X ω-u)]
          simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ (X ω-u)^4 by positivity)] using
            (pow_le_pow_left₀ (mul_nonneg hd.le hu) ht 4)
        · rw [Set.indicator_of_notMem h]
          exact by positivity)
      rw [integral_indicator_const _ hm, smul_eq_mul] at hh
      exact hh.trans h4
    have hmul := mul_le_mul_of_nonneg_right hmark (show 0 ≤ N^2/u^2 by positivity)
    have h' : μ.real E * (N*u)^2 * d^4 ≤ 4 := by
      calc
        _ = μ.real E * (d*u)^4 * (N^2/u^2) := by field_simp
        _ ≤ (u/N^3 + 3*u^2/N^2) * (N^2/u^2) := hmul
        _ = 1/(N*u) + 3 := by field_simp
        _ ≤ 4 := by linarith [(div_le_one (mul_pos hN hu')).mpr hbig]
    have hb := one_le_pow₀ hbig (n := 2)
    nlinarith only [h',mul_le_mul_of_nonneg_left hb
      (show 0 ≤ μ.real E * d^4 from mul_nonneg measureReal_nonneg (by positivity))]
  · have hd4 : d^4 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le hd1 4
    have hu2 : (N*u)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg hN.le hu) (le_of_not_ge hbig) 2
    calc
      _ ≤ 1 * 2 * 1 := mul_le_mul (mul_le_mul measureReal_le_one
        (by linarith : 1 + (N*u)^2 ≤ 2) (by positivity) zero_le_one) hd4
        (by positivity) (by norm_num)
      _ ≤ 8 := by norm_num

/-- A random time with a deficit is paid for by the mass of deterministic
times exhibiting a smaller deficit. -/
theorem jackpot_deficit_interval {F : ℝ → ℝ} (hF : MonotoneOn F (Icc 0 1))
    (hFM : Measurable F) {d u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hbad : F u ≤ (1-2*d)*u) :
    d*u ≤ (∫ t in Icc (0:ℝ) 1, if F t ≤ (1-d)*t then (1:ℝ) else 0) := by
  let S := Icc ((1-d)*u) u
  let E := {t | F t ≤ (1-d)*t}
  have hm : MeasurableSet E := measurableSet_le hFM (measurable_const.mul measurable_id)
  have hu0 := hu.1
  have hlow := mul_nonneg (sub_nonneg.mpr hd1) hu0
  have hle : (1-d)*u ≤ u := by nlinarith
  have hsub : S ⊆ E ∩ Icc (0:ℝ) 1 := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hlow.trans ht.1, ht.2.trans hu.2⟩
    refine ⟨(hF ht' hu ht.2).trans (hbad.trans ?_),ht'⟩
    have hx := mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr hd1)
    nlinarith only [hx, mul_nonneg (sq_nonneg d) hu0]
  have hfinite : volume (E ∩ Icc (0:ℝ) 1) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp)
  have hvol := measureReal_mono (μ := volume) hsub hfinite
  have heq : (∫ t in Icc (0:ℝ) 1, if F t ≤ (1-d)*t then (1:ℝ) else 0) =
      volume.real (E ∩ Icc (0:ℝ) 1) := by
    simpa only [Set.indicator, E, mem_setOf_eq, Pi.one_apply, measureReal_restrict_apply hm] using
      (integral_indicator_one (μ := volume.restrict (Icc (0:ℝ) 1)) hm)
  rw [heq]
  apply le_trans _ hvol
  unfold S
  rw [Real.volume_real_Icc_of_le hle]
  exact le_of_eq (by ring)

/-- Integrated fourth-moment control at an arbitrary random horizon.
The random horizon may depend on the entire clock configuration. -/
theorem jackpot_far_expectation (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω → ℝ → ℝ} {U : Ω → ℝ} {N d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hN : 0 < N)
    (hm : Measurable (Function.uncurry F)) (hU : Measurable U)
    (hmon : ∀ ω, MonotoneOn (F ω) (Icc 0 1))
    (hU01 : ∀ᵐ ω ∂μ, U ω ∈ Icc (0:ℝ) 1)
    (hbad : ∀ᵐ ω ∂μ, 0 < U ω → F ω (U ω) ≤ (1-2*d)*U ω)
    (hi : ∀ u ∈ Icc (0:ℝ) 1, Integrable (fun ω => (F ω u-u)^4) μ)
    (h4 : ∀ u ∈ Icc (0:ℝ) 1, (∫ ω, (F ω u-u)^4 ∂μ) ≤ u/N^3 + 3*u^2/N^2) :
    (∫ ω, U ω ∂μ) ≤ (8 * Real.pi / d^5) / N := by
  let S := Icc (0:ℝ) 1
  let f := fun (ω : Ω) (u : ℝ) => if F ω u ≤ (1-d)*u then (1:ℝ) else 0
  have hfm : Measurable (Function.uncurry f) := by
    exact Measurable.ite (measurableSet_le hm (measurable_const.mul measurable_snd))
      measurable_const measurable_const
  have hfi : Integrable (Function.uncurry f) (μ.prod (volume.restrict S)) := by
    apply Integrable.of_bound hfm.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun p => by
      change ‖if F p.1 p.2 ≤ (1-d)*p.2 then (1:ℝ) else 0‖ ≤ 1
      split_ifs <;> simp
  have hui : Integrable U μ := by
    apply Integrable.of_bound hU.aestronglyMeasurable 1
    filter_upwards [hU01] with ω hω
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hω.1).trans_le hω.2)
  have hbound : d * (∫ ω, U ω ∂μ) ≤ ∫ u in S, ∫ ω, f ω u ∂μ := by
    rw [← integral_const_mul, ← integral_integral_swap hfi]
    apply integral_mono_ae (hui.const_mul d) hfi.integral_prod_left
    filter_upwards [hU01, hbad] with ω hu h
    rcases hu.1.eq_or_lt with heq | hp
    · rw [← heq, mul_zero]
      apply integral_nonneg
      intro u
      change 0 ≤ if F ω u ≤ (1-d)*u then (1:ℝ) else 0
      split_ifs <;> norm_num
    · exact jackpot_deficit_interval (hmon ω) (hm.comp (measurable_const.prodMk measurable_id))
        hd hd1 hu (h hp)
  have hcont : Continuous (fun u : ℝ => 8 / d^4 * (1 + (N*u)^2)⁻¹) := by
    apply continuous_const.mul
    exact (show Continuous (fun u : ℝ => 1 + (N*u)^2) by fun_prop).inv₀ (fun u => by positivity)
  have hgi : IntegrableOn (fun u : ℝ => 8 / d^4 * (1 + (N*u)^2)⁻¹) S volume :=
    hcont.continuousOn.integrableOn_Icc
  have hfixed : (∫ u in S, ∫ ω, f ω u ∂μ) ≤ ∫ u in S, 8/d^4 * (1+(N*u)^2)⁻¹ := by
    apply integral_mono_ae hfi.integral_prod_right hgi
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))]
      with u hu
    have hX : Measurable (fun ω => F ω u) := hm.comp (measurable_id.prodMk measurable_const)
    have heq : (∫ ω, f ω u ∂μ) = μ.real {ω | F ω u ≤ (1-d)*u} := by
      exact integral_indicator_one (μ := μ) (measurableSet_le hX (measurable_const (a := (1-d)*u)))
    change (∫ ω, f ω u ∂μ) ≤ _
    rw [heq]
    exact jackpot_fixed_deficit μ hX hd hd1 hu.1 hN (hi u hu) (h4 u hu)
  have hint := jackpot_cauchy_integral (f := fun u => N*u) (D := fun _ => N)
    (a := 8 / d^4 / N) (l := 0) (r := N) (by positivity) hN.le (measurableSet_Icc (a := 0) (b := 1))
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hN.le)
    (fun _ hu => ⟨mul_nonneg hN.le hu.1, mul_le_of_le_one_right hN.le hu.2⟩)
    (fun _ _ => by simpa using ((hasDerivAt_id' _).const_mul N).hasDerivWithinAt)
  have heg (u : ℝ) : 8 / d^4 * (1+(N*u)^2)⁻¹ =
      8/d^4/N * (N * (1 + (N*u)^2)⁻¹) := by field_simp
  simp_rw [heg] at hfixed
  have hall := hbound.trans (hfixed.trans hint)
  apply le_of_mul_le_mul_left _ hd
  exact hall.trans_eq (by field_simp)

end ProphetSecretary.FixedHorizon
