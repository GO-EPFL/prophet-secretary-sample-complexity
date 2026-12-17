import ProphetSecretary.FixedHorizon.JackpotFar
import ProphetSecretary.Probability.FourthMoment
import ProphetSecretary.Reach.ZeroReach

/-!
# Instantiation of the disagreement bounds for independent uniform clocks

The remaining mass counts clocks strictly after the candidate time. All
bounds are under the original product clock law, including the far estimate
at an arbitrary clock-dependent time.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model.Instance ProphetSecretary.Probability
open ProphetSecretary.Reach.ZeroReach

variable {N : ℕ}

noncomputable def remainingMass (ω : Fin N → ℝ) (u : ℝ) : ℝ :=
  (∑ i, if 1-u < ω i ∧ ω i ≤ 1 then (1:ℝ) else 0) / N

lemma remainingMass_measurable {Ω : Type*} [MeasurableSpace Ω]
    {ω : Ω → Fin N → ℝ} {u : Ω → ℝ}
    (hω : Measurable ω) (hu : Measurable u) :
    Measurable (fun a => remainingMass (ω a) (u a)) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  have h := (measurable_pi_apply i).comp hω
  exact Measurable.ite ((measurableSet_lt (measurable_const.sub hu) h).inter
    (measurableSet_le h measurable_const)) measurable_const measurable_const

lemma remainingMass_mono (ω : Fin N → ℝ) : Monotone (remainingMass ω) := by
  intro u u' hu
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 1-u < ω i ∧ ω i ≤ 1
  · have h' : 1-u' < ω i ∧ ω i ≤ 1 := ⟨by linarith [h.1],h.2⟩
    rw [if_pos h,if_pos h']
  · rw [if_neg h]
    split_ifs <;> norm_num

lemma remainingMass_mem (hN : 0 < N) (ω : Fin N → ℝ) (u : ℝ) :
    remainingMass ω u ∈ Icc (0:ℝ) 1 := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hn.le
  · apply (div_le_one hn).mpr
    calc
      _ ≤ ∑ _i : Fin N, (1:ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = N := by simp

lemma remainingMass_eq (hN : 0 < N) (ω : Fin N → ℝ)
    (hω : ∀ i, ω i ≤ 1) (u : ℝ) :
    remainingMass ω u = 1 - empiricalCDF ω (1-u) := by
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hadd : ∀ i, (if 1-u < ω i ∧ ω i ≤ 1 then (1:ℝ) else 0) +
      (if ω i ≤ 1-u then (1:ℝ) else 0) = 1 := by
    intro i
    by_cases h : ω i ≤ 1-u
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h,hω i]
  rw [eq_sub_iff_add_eq,remainingMass,empiricalCDF,← add_div,← Finset.sum_add_distrib]
  simp only [hadd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self hn

lemma remainingMass_fourth (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ ω, (remainingMass ω u-u)^4 ∂clocksLaw N) ≤
        u/(N:ℝ)^3 + 3*u^2/(N:ℝ)^2 := by
  have he := uniform_interval_empirical_fourthMoment N hN
    (a := 1-u) (b := 1) (sub_nonneg.mpr hu.2) (sub_le_self _ hu.1) le_rfl
  rw [sub_sub_cancel] at he
  exact he

lemma remainingMass_fourth_integrable (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Integrable (fun ω => (remainingMass ω u-u)^4) (clocksLaw N) := by
  apply integrable_pow_of_bound
    ((remainingMass_measurable measurable_id measurable_const).sub_const u) zero_le_one
  exact Filter.Eventually.of_forall fun ω => by
    obtain ⟨h1,h2⟩ := remainingMass_mem hN ω u
    change |remainingMass ω u - u| ≤ 1
    exact abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- This event may depend on the entire extra-clock trajectory. In particular,
it can be chosen after seeing all the candidate comparisons. -/
theorem far_clocks (hN : 0 < N) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {U : (Fin N → ℝ) → ℝ} (hU : Measurable U)
    (hU01 : ∀ᵐ ω ∂clocksLaw N, U ω ∈ Icc (0:ℝ) 1)
    (hbad : ∀ᵐ ω ∂clocksLaw N, 0 < U ω →
      1 - empiricalCDF ω (1-U ω) ≤ (1-2*d)*U ω) :
    (∫ ω, U ω ∂clocksLaw N) ≤ (8 * Real.pi / d^5) / N := by
  apply jackpot_far_expectation (clocksLaw N) (F := remainingMass) hd hd1
    (Nat.cast_pos.mpr hN) (remainingMass_measurable measurable_fst measurable_snd) hU
    (fun ω => (remainingMass_mono ω).monotoneOn _) hU01 _
    (fun _ hu => remainingMass_fourth_integrable hN hu) (fun _ hu => remainingMass_fourth hN hu)
  filter_upwards [hbad, clocks_mem_unitInterval (n := N)] with ω hw hω
  rw [remainingMass_eq hN ω (fun i => (hω i).2)]
  exact hw

/-- Use a minimal width of one inverse sample size. The second term sums
to at most another inverse sample size for at most N original identities. -/
theorem near_clocks (hN : 0 < N) {S : Set ℝ} {v T : ℝ → ℝ} {x z ρ b l r : ℝ}
    (hb : 0 ≤ b) (hz : 0 < z) (hρ : 0 < ρ) (hlr : l ≤ r)
    (hS : MeasurableSet S) (hsub : S ⊆ Icc (0:ℝ) 1) (hsmall : ∀ u ∈ S, u ≤ b)
    (hv : MonotoneOn v S)
    (hRange : ∀ u ∈ S, ρ * (v u - x) /
      Real.sqrt (b/N + 1/(N:ℝ)^2) ∈ Icc l r)
    (hderiv : ∀ u ∈ S, HasDerivWithinAt v (z * T u) S u)
    (hT : ∀ u ∈ S, 0 ≤ T u)
    (houter : IntegrableOn (fun u => T u *
      (∫ ω, max 0 (|remainingMass ω u-u| - ρ * |v u - x|) ∂clocksLaw N)) S volume) :
    (∫ u in S, T u * (∫ ω, max 0 (|remainingMass ω u-u| - ρ * |v u - x|) ∂clocksLaw N))
      ≤ 10 * (b/N + 1/(N:ℝ)^2) / (ρ*z) * Real.pi := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let c := Real.sqrt (b/N + 1/(N:ℝ)^2)
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = b/N + 1/(N:ℝ)^2 := Real.sq_sqrt (by positivity)
  rw [← hc2]
  apply jackpot_integrated_near (clocksLaw N) (Y := fun u ω => remainingMass ω u-u)
    hc hz hρ hlr hS hv hRange hderiv hT _ _ _ houter
  · intro u hu
    have hmeas : Measurable (fun ω : Fin N → ℝ => remainingMass ω u-u) :=
      (remainingMass_measurable measurable_id measurable_const).sub_const u
    apply Integrable.of_bound (measurable_const.max
      ((continuous_abs.measurable.comp hmeas).sub_const (ρ * |v u - x|))).aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun ω => ?_
    have hr := remainingMass_mem hN ω u
    have hu' := hsub hu
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    apply max_le zero_le_one
    have hy : |remainingMass ω u-u| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hr.1,hu'.2], by linarith [hr.2,hu'.1]⟩
    exact (sub_le_self _ (mul_nonneg hρ.le (abs_nonneg _))).trans hy
  · exact fun _ hu => remainingMass_fourth_integrable hN (hsub hu)
  · intro u hu
    apply (remainingMass_fourth hN (hsub hu)).trans
    have hu' := (hsub hu).1
    have hub := hsmall u hu
    rw [show c^4 = (c^2)^2 by ring, hc2]
    have hu2 := pow_le_pow_left₀ hu' hub 2
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hu2 (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_right hub hn.le, mul_nonneg hb hn.le,
      sq_nonneg (b*(N:ℝ))]

end ProphetSecretary.FixedHorizon
