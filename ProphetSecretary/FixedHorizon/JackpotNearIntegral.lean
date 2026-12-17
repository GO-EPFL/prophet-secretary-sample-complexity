import ProphetSecretary.FixedHorizon.JackpotNear

/-! # Averaging the near-clock contribution over all original arrival times -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n N : ℕ}

theorem cauchy_line {c a ρ : ℝ} (hc : 0 < c) (ha : 0 < a) (hρ : 0 < ρ) (r : ℝ) :
    (∫ t, 10*c*(1 + (ρ*a*(t-r)/c)^2)⁻¹ ∂Instance.uniformClock) ≤
        10*c^2/(ρ*a)*Real.pi := by
  let f := fun t : ℝ => ρ*a*(t-r)/c
  have hm : Monotone f := by
    intro u v huv
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right huv r) (mul_nonneg hρ.le ha.le)) hc.le
  have hder (t : ℝ) : HasDerivAt f (ρ*a/c) t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const r).const_mul (ρ*a)).div_const c)
  have hscale := jackpot_cauchy_integral (f := f) (D := fun _ => ρ*a/c)
    (a := 10*c^2/(ρ*a)) (l := f 0) (r := f 1) (by positivity)
    (hm zero_le_one) (measurableSet_Icc (a := (0:ℝ)) (b := 1)) (hm.monotoneOn _)
    (fun _ ht => ⟨hm ht.1,hm ht.2⟩) (fun t _ => (hder t).hasDerivWithinAt)
  apply le_trans _ hscale
  unfold Instance.uniformClock
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only [f]
  field_simp

theorem near_clock_fixed_outside (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z x ρ : ℝ} (hN : 0 < N) (hz : 0 < z)
    (hx : 0 < x) (hρ : 0 < ρ) (i : Fin n) (u : Fin n → ℝ) :
    (∫ t, nearDiscrepancy N ρ z x (outsideContinuation P z i u) t ∂Instance.uniformClock) ≤
      (40*Real.pi*(2*x/z/N+1/(N:ℝ)^2)/(ρ*z*x)) *
        (lateMass (marginalMeans P) (2*x/z) u + x) := by
  let a := z*x/(4*(lateMass (marginalMeans P) (2*x/z) u + x))
  let c := Real.sqrt (2*x/z/N + 1/(N:ℝ)^2)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hs := lateMass_nonneg (marginalMeans_nonneg P) (2*x/z) u
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = 2*x/z/N + 1/(N:ℝ)^2 := Real.sq_sqrt (by positivity)
  obtain ⟨r,hr⟩ := jackpot_center_all P hP hz hx i u
  have hcont : Continuous (fun t : ℝ => 10*c*(1+(ρ*a*(t-r)/c)^2)⁻¹) := by
    apply continuous_const.mul
    exact (show Continuous (fun t : ℝ => 1+(ρ*a*(t-r)/c)^2) by fun_prop).inv₀ (fun _ => by positivity)
  apply le_trans _ ((cauchy_line hc ha hρ r).trans_eq ?_)
  · apply integral_mono_of_nonneg (Eventually.of_forall fun t => nearDiscrepancy_nonneg _ _ _ _ _ t)
      (hcont.continuousOn.integrableOn_Icc (μ := volume))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))]
      with t ht
    exact nearDiscrepancy_cauchy hN hz hx hρ ha hc hc2 ht _ (hr t ht)
  · rw [hc2]
    unfold a
    field_simp
    ring

/-- The extra 1/N² per candidate can be summed since at most N original
identities remain after compression. -/
theorem near_clock_all_outside (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z x ρ : ℝ} (hN : 0 < N) (hz : 0 < z)
    (hx : 0 < x) (hρ : 0 < ρ) (i : Fin n) :
    (∫ u, ∫ t, nearDiscrepancy N ρ z x (outsideContinuation P z i u) t
        ∂Instance.uniformClock ∂Instance.clocksLaw n) ≤
      40*Real.pi/(ρ*z) * (2*P.totalFirstMoment/z+1) * (2*x/z/N+1/(N:ℝ)^2) := by
  let a := marginalMeans P
  let b := 2*x/z
  let K := 40*Real.pi*(2*x/z/N+1/(N:ℝ)^2)/(ρ*z*x)
  have hK : 0 ≤ K := by unfold K; positivity
  have hS := integrable_lateMass a b
  have hI : Integrable (fun u => K*(lateMass a b u+x)) (Instance.clocksLaw n) :=
    (hS.add (integrable_const x)).const_mul K
  have hpush : (∫ u, ∫ t, nearDiscrepancy N ρ z x (outsideContinuation P z i u) t
      ∂Instance.uniformClock ∂Instance.clocksLaw n) ≤
      ∫ u, K*(lateMass a b u+x) ∂Instance.clocksLaw n := by
    refine integral_mono_of_nonneg ?_ hI ?_
    · exact Eventually.of_forall fun u => integral_nonneg
        (fun t => nearDiscrepancy_nonneg _ _ _ _ _ t)
    · exact Eventually.of_forall fun u => near_clock_fixed_outside P hP hN hz hx hρ i u
  apply hpush.trans
  rw [integral_const_mul, integral_add hS (integrable_const x),
    integral_const, probReal_univ, one_smul]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (integral_lateMass_le (marginalMeans_nonneg P)
      (show 0 ≤ b by unfold b; positivity)) (le_refl x)) hK).trans_eq
  change K * (b * P.totalFirstMoment + x) = _
  unfold K b
  field_simp

end ProphetSecretary.FixedHorizon
