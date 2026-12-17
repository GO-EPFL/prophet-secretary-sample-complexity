import ProphetSecretary.FixedHorizon.JackpotOutside

/-! # The total contribution of near displacements to the scalar payoff -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n N : ℕ}

noncomputable def nearMean (P : Instance n) (N : ℕ) (ρ z : ℝ) (i : Fin n)
    (ω : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := nearMoment P N ρ z i ω.1 ω.2

lemma nearMean_integrable (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hN : 0 < N) {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 < z) (i : Fin n) :
    Integrable (nearMean P N ρ z i) (P.valuesLaw.prod (Instance.clocksLaw n)) := by
  apply Integrable.of_bound
    (nearMoment_measurable P hP hz i measurable_fst measurable_snd).aestronglyMeasurable 1
  have hclock :=
    (measurePreserving_snd (μ := P.valuesLaw) (ν := Instance.clocksLaw n)).quasiMeasurePreserving.ae
      (Instance.clocks_mem_unitInterval (n := n))
  filter_upwards [hclock] with ω hu
  have hh := nearMoment_range P hN (z:=z) hρ i ω.1 ω.2 (hu i)
  exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hh.1).trans_le hh.2)

theorem nearMean_integral (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hN : 0 < N) {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 < z) (i : Fin n) :
    (∫ ω, nearMean P N ρ z i ω ∂P.valuesLaw.prod (Instance.clocksLaw n)) ≤
      40*Real.pi/(ρ*z)*(2*P.totalFirstMoment/z+1)*(2*marginalMeans P i/z/N+1/(N:ℝ)^2) := by
  let K := 40*Real.pi/(ρ*z)*(2*P.totalFirstMoment/z+1)
  let F := fun x : Fin n → ℝ => 2*x i/z/N+1/(N:ℝ)^2
  have hx := P.integrable_coordinate_of_maximum hP i
  have hF : Integrable F P.valuesLaw :=
    (((hx.const_mul 2).div_const z).div_const N).add (integrable_const _)
  have hEq : (∫ x, K * F x ∂P.valuesLaw) = K*(2*marginalMeans P i/z/N+1/(N:ℝ)^2) := by
    rw [integral_const_mul]
    unfold F
    rw [integral_add (((hx.const_mul 2).div_const z).div_const N) (integrable_const _),
        integral_div,integral_div,integral_const_mul,integral_const,probReal_univ,one_smul,
        P.integral_coordinate i]
    rfl
  have hi := nearMean_integrable P hP hN hρ hz i
  rw [integral_prod _ hi, ← hEq]
  apply integral_mono_ae hi.integral_prod_left (hF.const_mul K)
  filter_upwards [P.ae_nonnegative] with x hx'
  exact nearMoment_integral_clocks P hP hN hρ hz i x (hx' i)

noncomputable def nearConstant (P : Instance n) (ρ z : ℝ) : ℝ :=
  40*Real.pi/(ρ*z) * (2*P.totalFirstMoment/z+1)^2

theorem nearMean_sum (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hN : 0 < N) (hn : n ≤ N) {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 < z) :
    (∫ ω, ∑ i, nearMean P N ρ z i ω ∂P.valuesLaw.prod (Instance.clocksLaw n)) ≤
      nearConstant P ρ z / N := by
  let K := 40*Real.pi/(ρ*z)*(2*P.totalFirstMoment/z+1)
  have hs : 0 ≤ P.totalFirstMoment := Finset.sum_nonneg (fun j _ => marginalMeans_nonneg P j)
  have hK : 0 ≤ K := by unfold K; positivity
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [integral_finsetSum _ (fun i _ => nearMean_integrable P hP hN hρ hz i)]
  apply (Finset.sum_le_sum (fun i _ => nearMean_integral P hP hN hρ hz i)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,← Finset.sum_div,← Finset.sum_div,← Finset.mul_sum]
  change K * (2 * P.totalFirstMoment / z / N + n * (1 / (N:ℝ)^2)) ≤ _
  have hnn : (n:ℝ) ≤ N := Nat.cast_le.mpr hn
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hnn (show 0 ≤ 1 / (N:ℝ)^2 by positivity))) hK).trans_eq
  unfold nearConstant K
  field_simp

end ProphetSecretary.FixedHorizon
