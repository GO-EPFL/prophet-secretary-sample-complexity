import ProphetSecretary.FixedHorizon.CompressionTail

/-!
# Premium estimates under the common outside policy
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

noncomputable def designReach (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (z : ℝ) (hz : 0 < z) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  Policy.clockConditionalReach (Seed := Unit) (Q.valuePolicy hQ zero_le_one hz.le).rule
    P (Measure.dirac ()) u i

noncomputable def premium (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (z : ℝ) (hz : 0 < z) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  designReach Q P hQ z hz u i * positivePremium (P.law i) 1 (designThreshold Q z u i)

noncomputable def outsidePremium (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (z : ℝ) (hz : 0 < z) (i : Fin n) (μ : Measure ℝ) (u : Fin n → ℝ) : ℝ :=
  designReach Q Q hQ z hz u i * positivePremium μ 1 (designThreshold Q z u i)

lemma integrable_outsidePremium (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 < z) (i : Fin n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    Integrable (outsidePremium Q hQ z hz i μ) (Instance.clocksLaw n) := by
  have hr : Measurable (fun u => designReach Q Q hQ z hz u i) :=
    Policy.measurable_clockConditionalReach (Seed := Unit) _
      (Q.valueThreshold_policy_isMeasurable hQ zero_le_one hz.le) Q (Measure.dirac ()) i
  have ht : Measurable (fun u => designThreshold Q z u i) :=
    Q.measurable_continuationAtArrival hQ zero_lt_one hz.le (x := fun _ => fun _ => 0)
      (u := id) (fun _ => measurable_const) (fun j => measurable_pi_apply j) i
  apply Integrable.of_bound (hr.mul ((positivePremium_continuous μ hi 1).measurable.comp
    ht)).aestronglyMeasurable (∫ x, x ∂μ)
  filter_upwards with u
  have hv : 0 ≤ designThreshold Q z u i :=
    Q.continuationAtArrival_nonnegative hQ zero_le_one hz.le _ _ _
  have hp := positivePremium_le_firstMoment μ hi hnn zero_le_one hv
  rw [one_mul] at hp
  have h0 : 0 ≤ designReach Q Q hQ z hz u i := Policy.clockConditionalReach_nonnegative _ _ _ _ _
  have h1 : designReach Q Q hQ z hz u i ≤ 1 := Policy.clockConditionalReach_le_one _ _ _ _ _
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (positivePremium_nonnegative _ _ _))]
  exact (mul_le_of_le_one_left (positivePremium_nonnegative _ _ _) h1).trans hp

lemma evaluation_via_premiums (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (D : Finset (Fin n)) (hzero : ∀ j ∈ D, Q.law j = Measure.dirac 0)
    (hout : ∀ j ∉ D, P.law j = Q.law j)
    {z : ℝ} (hz : 0 < z) :
    (Q.valuePolicy hQ zero_le_one hz.le).scalarObjective P 1 z - optimalScalarValue Q 1 z =
      ∫ u, ∑ i ∈ D, premium Q P hQ z hz u i ∂Instance.clocksLaw n := by
  have hr := Q.valuePolicy_residualIdentity_clocks P hQ hP zero_lt_one hz.le
  dsimp only at hr
  rw [← neg_sub, hr, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with u
  rw [← Finset.sum_neg_distrib]
  apply Eq.trans (Finset.sum_subset (Finset.subset_univ D) _).symm
  · apply Finset.sum_congr rfl
    intro i hi
    have hv : 0 ≤ designThreshold Q z u i :=
      Q.continuationAtArrival_nonnegative hQ zero_le_one hz.le _ _ _
    have hp : positivePremium (Q.law i) 1 (designThreshold Q z u i) = 0 := by
      rw [hzero i hi, positivePremium, integral_dirac, one_mul,
        max_eq_right (sub_nonpos.mpr hv)]
    change -(designReach Q P hQ z hz u i * (positivePremium (Q.law i) 1 (designThreshold Q z u i) -
      positivePremium (P.law i) 1 (designThreshold Q z u i))) = _
    rw [hp, zero_sub, mul_neg, neg_neg]
    rfl
  · intro i _ hi
    rw [Instance.transitionResidual, Instance.lawResidual, hout i hi, sub_self, mul_zero, neg_zero]

lemma integrable_premium_sum (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw) (D : Finset (Fin n))
    {z : ℝ} (hz : 0 < z) :
    Integrable (fun u => ∑ i ∈ D, premium Q P hQ z hz u i) (Instance.clocksLaw n) := by
  apply integrable_finsetSum
  intro i _
  have hr : Measurable (fun u => designReach Q P hQ z hz u i) :=
    Policy.measurable_clockConditionalReach (Seed := Unit) _
      (Q.valueThreshold_policy_isMeasurable hQ zero_le_one hz.le) P (Measure.dirac ()) i
  have ht : Measurable (fun u => designThreshold Q z u i) :=
    Q.measurable_continuationAtArrival hQ zero_lt_one hz.le (x := fun _ => fun _ => 0)
      (u := id) (fun _ => measurable_const) (fun j => measurable_pi_apply j) i
  have hi := P.integrable_maximum_iff.mp hP i
  apply Integrable.of_bound (hr.mul ((positivePremium_continuous (P.law i) hi 1).measurable.comp
    ht)).aestronglyMeasurable (marginalMeans P i)
  filter_upwards with u
  have hv : 0 ≤ designThreshold Q z u i :=
    Q.continuationAtArrival_nonnegative hQ zero_le_one hz.le _ _ _
  have hp := positivePremium_le_firstMoment _ hi (P.nonnegative i) zero_le_one hv
  rw [one_mul] at hp
  have h0 : 0 ≤ designReach Q P hQ z hz u i := Policy.clockConditionalReach_nonnegative _ _ _ _ _
  have h1 : designReach Q P hQ z hz u i ≤ 1 := Policy.clockConditionalReach_le_one _ _ _ _ _
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (positivePremium_nonnegative _ _ _))]
  exact (mul_le_of_le_one_left (positivePremium_nonnegative _ _ _) h1).trans hp

theorem outsidePremium_sum_le (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (D : Finset (Fin n)) (hzero : ∀ j ∈ D, Q.law j = Measure.dirac 0)
    (hout : ∀ j ∉ D, P.law j = Q.law j)
    {z : ℝ} (hz : 0 < z) :
    (∑ i ∈ D, ∫ u, outsidePremium Q hQ z hz i (P.law i) u ∂Instance.clocksLaw n) ≤
      optimalScalarValue P 1 z - optimalScalarValue Q 1 z +
        (∑ i ∈ D, marginalMeans P i)^2 / z := by
  let d := ∑ i ∈ D, marginalMeans P i
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => marginalMeans_nonneg P i
  have he (i : Fin n) (_ : i ∈ D) :=
    integrable_outsidePremium Q hQ hz i (P.law i) (P.integrable_maximum_iff.mp hP i)
      (P.nonnegative i)
  let c := fun u => ∑ j ∈ D, eligibleTail P z j u
  have hc : Integrable c (Instance.clocksLaw n) :=
    integrable_finsetSum _ fun j _ => integrable_eligibleTail P z j
  have hcost : (∫ u, c u ∂Instance.clocksLaw n) ≤ d/z := by
    unfold c d
    rw [integral_finsetSum _ (fun j _ => integrable_eligibleTail P z j), Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => integral_eligibleTail_le P hP hz k
  rw [← integral_finsetSum D he]
  have hi := integrable_premium_sum Q P hQ hP D hz
  have hcmp : (∫ u, ∑ i ∈ D, outsidePremium Q hQ z hz i (P.law i) u ∂Instance.clocksLaw n) ≤
      ∫ u, (∑ i ∈ D, premium Q P hQ z hz u i) + d*c u ∂Instance.clocksLaw n := by
    apply integral_mono_ae (integrable_finsetSum D he) (hi.add (hc.const_mul d))
    filter_upwards [Instance.clocks_mem_unitInterval (n := n)] with u hu
    change (∑ i ∈ D, outsidePremium Q hQ z hz i (P.law i) u) ≤
      (∑ i ∈ D, premium Q P hQ z hz u i) + d*c u
    unfold d
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hs := clock_reach_difference Q P hQ D hzero hout hz u i (hu i).2
    have h0 : 0 ≤ designReach Q Q hQ z hz u i - designReach Q P hQ z hz u i :=
      sub_nonneg.mpr hs.1
    have hv : 0 ≤ designThreshold Q z u i :=
      Q.continuationAtArrival_nonnegative hQ zero_le_one hz.le _ _ _
    have hp := positivePremium_le_firstMoment _ (P.integrable_maximum_iff.mp hP i)
      (P.nonnegative i) zero_le_one hv
    rw [one_mul] at hp
    rw [← sub_le_iff_le_add', outsidePremium, premium, ← sub_mul, mul_comm (marginalMeans P i)]
    exact mul_le_mul hs.2 hp (positivePremium_nonnegative _ _ _) (h0.trans hs.2)
  rw [integral_add hi (hc.const_mul d), integral_const_mul,
    ← evaluation_via_premiums Q P hQ hP D hzero hout hz] at hcmp
  have hopt := scalarObjective_le_optimal (Q.valuePolicy hQ zero_le_one hz.le) P hP zero_le_one hz.le
  have hd2 : d * (d/z) = d^2/z := by ring
  exact hcmp.trans (add_le_add (sub_le_sub_left_or_right hopt)
    ((mul_le_mul_of_nonneg_left hcost hd).trans_eq hd2))
  where
    sub_le_sub_left_or_right {a b : ℝ} (h : a ≤ b) : a - optimalScalarValue Q 1 z ≤
      b - optimalScalarValue Q 1 z := by linarith only [h]

end ProphetSecretary.FixedHorizon
