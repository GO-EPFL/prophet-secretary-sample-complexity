import ProphetSecretary.FixedHorizon.CompressionBand
import ProphetSecretary.Model.RewardDuration
import ProphetSecretary.Model.ScalarBands
import ProphetSecretary.Model.StopLossStability

/-!
An actual Bellman continuation stays in a one-sided window only briefly.
All clocks except the candidate's clock are fixed when integrating the
pointwise decision loss. Averaging their late mass avoids a factor n.
-/

open MeasureTheory Set
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

noncomputable def outsideContinuation (P : Instance n) (z : ℝ)
    (i : Fin n) (u : Fin n → ℝ) (t : ℝ) : ℝ :=
  P.continuationValue (otherUnseen u i t) (max 0 (1-t)) 1 z

lemma measurable_outsideContinuation (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0 < z)
    (i : Fin n) (u : Fin n → ℝ) :
    Measurable (outsideContinuation P z i u) := by
  have h := P.measurable_candidateGap hP zero_le_one hz.le i 0 u
  unfold Instance.candidateGap at h
  simp only [mul_zero,zero_sub,measurable_neg_iff] at h
  exact h

lemma outsideContinuation_floor (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0 < z)
    (i : Fin n) (u : Fin n → ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    z * (1-t) ≤ outsideContinuation P z i u t := by
  rw [outsideContinuation, max_eq_right (sub_nonneg.mpr ht.2)]
  exact P.durationWeight_le_continuationValue hP _ (sub_nonneg.mpr ht.2) zero_le_one hz.le

lemma outsideContinuation_local_slope (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z d x : ℝ} (hz : 0 < z)
    (hx : 0 < x) (i : Fin n) (u : Fin n → ℝ)
    (hsmall : d ≤ x/2)
    (t : ℝ) (ht : t ∈ mergeBand (outsideContinuation P z i u) x d)
    (r : ℝ) (hr : r ∈ mergeBand (outsideContinuation P z i u) x d)
    (htr : t ≤ r) :
    z*x/(2*(2*lateMass (marginalMeans P) (x/z) u + x)) * (r-t) ≤
      outsideContinuation P z i u t - outsideContinuation P z i u r := by
  let B := otherUnseen u i r
  let Q := P.restrictTo B
  let s := lateMass (marginalMeans P) (x/z) u
  have hs : 0 ≤ s := lateMass_nonneg (marginalMeans_nonneg P) _ _
  have ht0 := sub_nonneg.mpr ht.1.2
  have hr0 := sub_nonneg.mpr hr.1.2
  have hr1 := (outsideContinuation_floor P hP hz i u r hr.1).trans hr.2.2
  have hleft : 1-x/z ≤ r := by
    have h : 1-r ≤ x/z := (le_div_iff₀ hz).mpr ((mul_comm _ _).trans_le hr1)
    linarith only [h]
  have hmean : Q.totalFirstMoment ≤ s := by
    change (∑ j : Fin B.card, marginalMeans P (stateEmbedding B j)) ≤ _
    rw [sum_stateEmbedding]
    change (∑ j ∈ B, marginalMeans P j) ≤ ∑ j, if 1-x/z ≤ u j then marginalMeans P j else 0
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => marginalMeans_nonneg P j)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft.trans (Finset.mem_filter.mp hj).2⟩
  have hv : x/2 ≤ optimalScalarValue Q 1 (z*(1-r)) := by
    have hlow := hr.2.1
    rw [outsideContinuation, max_eq_right hr0] at hlow
    exact (show x/2 ≤ x-d by linarith only [hsmall]).trans hlow
  have hQ := P.restrictTo_integrable_maximum B hP
  let π := Q.valuePolicy hQ zero_le_one (mul_nonneg hz.le hr0)
  have hD : x/(2*(2*s+x)) ≤ π.expectedDuration Q := by
    have hlevel := hv.trans (Q.valuePolicy_value_le_duration hQ zero_lt_one (mul_nonneg hz.le hr0))
    have hcoef : 2 * 1 * Q.totalFirstMoment + z * (1-r) ≤ 2*s+x := by
      linarith only [hmean, hr1]
    have hupper := hlevel.trans (mul_le_mul_of_nonneg_left hcoef (π.expectedDuration_nonnegative Q))
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hupper]
  have hstep := Q.remainingHorizon_support hQ zero_lt_one hz.le ht0 hr0
  have hsub := P.optimalScalarValue_restrictTo_mono hP (otherUnseen_antitone u i htr)
    zero_le_one (mul_nonneg hz.le ht0)
  have hstep' : optimalScalarValue Q 1 (z*(1-r)) + z*((1-t)-(1-r))*π.expectedDuration Q ≤
      optimalScalarValue (P.restrictTo (otherUnseen u i t)) 1 (z*(1-t)) := hstep.trans hsub
  rw [outsideContinuation, outsideContinuation, max_eq_right ht0, max_eq_right hr0]
  change z*x/(2*(2*s+x))*(r-t) ≤ optimalScalarValue _ _ _ - optimalScalarValue Q _ _
  have hmul := mul_le_mul_of_nonneg_left hD (mul_nonneg hz.le (sub_nonneg.mpr htr))
  rw [show z * (r-t) * (x/(2*(2*s+x))) = z*x/(2*(2*s+x))*(r-t) by ring] at hmul
  apply hmul.trans
  rw [show r-t = (1-t)-(1-r) by ring]
  exact le_sub_iff_add_le'.mpr hstep'

/-- The candidate-clock loss bound averaged over the remaining clocks.
The inner integral includes the probability that the additional clock is pending. -/
theorem expected_outside_band (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z d x : ℝ} (hz : 0 < z)
    (hd : 0 ≤ d) (hx : 0 < x) (i : Fin n) :
    (∫ u, ∫ t, (mergeBand (outsideContinuation P z i u) x d).indicator
      (fun t => d * (1-t)) t ∂Instance.uniformClock ∂Instance.clocksLaw n) ≤
      (2*d^2/z^2)*(2*P.totalFirstMoment/z+1)*x := by
  let a := marginalMeans P
  let b := x/z
  let C := 2*d^2/z^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hnn := marginalMeans_nonneg P
  have hS := integrable_lateMass a b
  have hI : Integrable (fun u => C*(2*lateMass a b u + x)) (Instance.clocksLaw n) :=
    ((hS.const_mul 2).add (integrable_const x)).const_mul C
  calc
    _ ≤ ∫ u, C*(2*lateMass a b u+x) ∂Instance.clocksLaw n := by
      refine integral_mono_of_nonneg ?_ hI ?_
      · filter_upwards with u
        change 0 ≤ _
        apply integral_nonneg_of_ae
        filter_upwards with t
        by_cases h : t ∈ mergeBand (outsideContinuation P z i u) x d
        · rw [Set.indicator_of_mem h]
          exact mul_nonneg hd (sub_nonneg.mpr h.1.2)
        · rw [Set.indicator_of_notMem h]
          exact le_rfl
      · filter_upwards with u
        exact integrated_mergeBand_loss hx hd hz (lateMass_nonneg hnn b u)
          (measurable_outsideContinuation P hP hz i u)
          (outsideContinuation_floor P hP hz i u)
          (outsideContinuation_local_slope P hP hz hx i u)
    _ ≤ C*(2*(b*P.totalFirstMoment)+x) := by
      rw [integral_const_mul, integral_add (hS.const_mul 2) (integrable_const x),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (integral_lateMass_le hnn (div_nonneg hx.le hz.le)) (by norm_num)) le_rfl) hC
    _ = _ := by unfold C b; ring

end ProphetSecretary.FixedHorizon
