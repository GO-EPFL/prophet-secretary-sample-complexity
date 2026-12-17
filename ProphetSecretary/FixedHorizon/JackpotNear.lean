import ProphetSecretary.FixedHorizon.JackpotSlope
import ProphetSecretary.FixedHorizon.JackpotClocks

/-! # A near-clock bound including the actual prophet-secretary continuation -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

theorem jackpot_center_all (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z x : ℝ} (hz : 0 < z)
    (hx : 0 < x) (i : Fin n) (u : Fin n → ℝ) :
    ∃ r : ℝ, ∀ t ∈ Icc (0:ℝ) 1, 1 - t ≤ 2*x/z →
      z*x/(4*(lateMass (marginalMeans P) (2*x/z) u + x)) * |t-r| ≤
        |x - outsideContinuation P z i u t| := by
  obtain ⟨r,hr⟩ := jackpot_actual_center P hP hz hx i u
  let b := 2*x/z
  let c := max (1-b) (min 1 r)
  let s := lateMass (marginalMeans P) (2*x/z) u
  let a := z*x/(4*(s+x))
  have hs : 0 ≤ s := lateMass_nonneg (marginalMeans_nonneg P) _ _
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨c,?_⟩
  intro t ht hu
  have htl : 1-b ≤ t := by unfold b; linarith only [hu]
  have hcl : 1-b ≤ c := le_max_left _ _
  have hcu : c ≤ 1 := max_le (by linarith only [hb]) (min_le_left _ _)
  by_cases hfloor : x/2 ≤ outsideContinuation P z i u t
  · have he : |t-c| ≤ |t-r| := by
      rcases le_total r (1-b) with h | h
      · have hrc : c = 1-b := max_eq_left ((min_le_right _ _).trans h)
        rw [hrc, abs_of_nonneg (sub_nonneg.mpr htl),
          abs_of_nonneg (sub_nonneg.mpr (h.trans htl))]
        linarith
      rcases le_total r 1 with h' | h'
      · have hrc : c = r := by unfold c; rw [min_eq_right h',max_eq_right h]
        rw [hrc]
      · have hrc : c = 1 := by unfold c; rw [min_eq_left h',max_eq_right (by linarith)]
        rw [hrc, abs_of_nonpos (sub_nonpos.mpr ht.2),
          abs_of_nonpos (sub_nonpos.mpr (ht.2.trans h'))]
        linarith
    exact (mul_le_mul_of_nonneg_left he ha.le).trans (hr t ht hu hfloor)
  · have he : |t-c| ≤ b := abs_le.mpr ⟨by linarith only [htl,hcu],by linarith only [ht.2,hcl]⟩
    have hab : a*b ≤ x/2 := by
      unfold a b
      field_simp
      nlinarith only [hs]
    exact (mul_le_mul_of_nonneg_left he ha.le).trans (hab.trans
      (le_trans (by linarith only [hfloor] : x/2 ≤ x - outsideContinuation P z i u t) (le_abs_self _)))

/-- The remaining-clock error at a deterministic candidate time. -/
noncomputable def nearDiscrepancy (N : ℕ) (ρ z x : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 1-t ≤ 2*x/z then
    ∫ ω, max 0 (|remainingMass ω (1-t)-(1-t)| - ρ*|x-V t|) ∂Instance.clocksLaw N
  else 0

lemma nearDiscrepancy_nonneg (N : ℕ) (ρ z x : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    0 ≤ nearDiscrepancy N ρ z x V t := by
  unfold nearDiscrepancy
  split
  · exact integral_nonneg fun _ => le_max_left _ _
  · exact le_rfl

lemma nearDiscrepancy_cauchy (hN : 0 < N) {ρ z x c a r t : ℝ}
    (hz : 0 < z) (hx : 0 < x) (hρ : 0 < ρ) (ha : 0 < a) (hc : 0 < c)
    (hc2 : c^2 = 2*x/z/N + 1/(N:ℝ)^2) (ht : t ∈ Icc (0:ℝ) 1)
    (V : ℝ → ℝ) (hr : 1-t ≤ 2*x/z → a*|t-r| ≤ |x-V t|) :
    nearDiscrepancy N ρ z x V t ≤ 10*c*(1 + (ρ*a*(t-r)/c)^2)⁻¹ := by
  unfold nearDiscrepancy
  split
  case isFalse => positivity
  case isTrue h =>
    have hn := Nat.cast_pos (α := ℝ) |>.mpr hN
    have hu : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have h4 : (∫ ω, (remainingMass ω (1-t)-(1-t))^4 ∂Instance.clocksLaw N) ≤ 4*c^4 := by
      apply (remainingMass_fourth hN hu).trans
      rw [show c^4 = (c^2)^2 by ring,hc2]
      let b := 2*x/z
      have hb : 0 ≤ b := by unfold b; positivity
      have hu2 := pow_le_pow_left₀ hu.1 h 2
      change (1-t)/(N:ℝ)^3 + 3*(1-t)^2/(N:ℝ)^2 ≤ 4*(b/N+1/(N:ℝ)^2)^2
      change 1-t ≤ b at h
      change (1-t)^2 ≤ b^2 at hu2
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hu2 (sq_nonneg (N:ℝ)),
        mul_le_mul_of_nonneg_right h hn.le, mul_nonneg hb hn.le, sq_nonneg (b*(N:ℝ))]
    have hi : Integrable (fun ω => max 0
        (|remainingMass ω (1-t)-(1-t)| - ρ*|x-V t|)) (Instance.clocksLaw N) := by
      have hm : Measurable (fun ω : Fin N → ℝ => remainingMass ω (1-t)-(1-t)) :=
        (remainingMass_measurable measurable_id measurable_const).sub_const _
      apply Integrable.of_bound (measurable_const.max
        ((continuous_abs.measurable.comp hm).sub_const _)).aestronglyMeasurable 1
      refine Eventually.of_forall fun ω => ?_
      have hr' := remainingMass_mem hN ω (1-t)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      apply max_le zero_le_one
      have hy : |remainingMass ω (1-t)-(1-t)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hr'.1,hu.2],by linarith [hr'.2,hu.1]⟩
      exact (sub_le_self _ (mul_nonneg hρ.le (abs_nonneg _))).trans hy
    apply (jackpot_fixed_time _ hc (mul_nonneg hρ.le (abs_nonneg _)) hi
      (remainingMass_fourth_integrable hN hu) h4).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hscale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hr h) hρ.le) hc.le
    have hpow := pow_le_pow_left₀ (by positivity) hscale 2
    simp only [div_pow, mul_pow,sq_abs] at hpow ⊢
    simpa only [mul_assoc] using add_le_add_right hpow (1:ℝ)

end ProphetSecretary.FixedHorizon
