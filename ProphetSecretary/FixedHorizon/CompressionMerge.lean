import ProphetSecretary.FixedHorizon.CompressionSwap
import ProphetSecretary.FixedHorizon.CompressionRegret

/-! # Quadratic value comparison for merging one whole block -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model
variable {n m : ℕ}

theorem compressed_premium_le (P : Instance n) (g : Fin n → Fin m) (j : Fin m)
    (hP : Integrable Instance.maximum P.valuesLaw) {v : ℝ} (hv : 0 ≤ v) :
    positivePremium ((compressed P g).law j) 1 v ≤
      ∑ i ∈ block g j, positivePremium (P.law i) 1 v := by
  let h := fun x => max ((1:ℝ)*x-v) 0
  have hm : Measurable h := (measurable_const.mul measurable_id |>.sub measurable_const).max
    measurable_const
  have hI (i : Fin n) (_ : i ∈ block g j) :
      Integrable (fun x : Fin n → ℝ => h (x i)) P.valuesLaw :=
    (measurePreserving_eval P.law i).integrable_comp_of_integrable
      (integrable_positivePart (P.law i) (P.integrable_maximum_iff.mp hP i) 1 v)
  change (∫ x, h x ∂P.valuesLaw.map (blockMaximum g j)) ≤ _
  rw [integral_map (measurable_blockMaximum g j).aemeasurable hm.aestronglyMeasurable]
  have hInt (i : Fin n) :
      positivePremium (P.law i) 1 v = ∫ x : Fin n → ℝ, h (x i) ∂P.valuesLaw := by
    have hmap := (measurePreserving_eval P.law i).map_eq
    have he := integral_map (μ := Measure.pi P.law) (φ := Function.eval i)
      (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
    rw [hmap] at he
    exact he
  simp_rw [hInt]
  rw [← integral_finsetSum _ hI]
  refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ hI) ?_
  · exact Eventually.of_forall fun _ => le_max_right _ _
  · filter_upwards with x
    have h0 : 0 ≤ ∑ i ∈ block g j, h (x i) :=
      Finset.sum_nonneg fun _ _ => le_max_right _ _
    unfold h
    apply max_le _ h0
    rw [one_mul, sub_le_iff_le_add]
    apply (blockMaximum_le_iff g j x (add_nonneg h0 hv)).mpr
    intro i hi
    have hl : h (x i) ≤ ∑ k ∈ block g j, h (x k) := Finset.single_le_sum
      (s := block g j) (f := fun k => h (x k)) (a := i) (fun _ _ => le_max_right _ _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hx : x i - v ≤ h (x i) := by unfold h; rw [one_mul]; exact le_max_left _ _
    exact sub_le_iff_le_add.mp (hx.trans hl)

/-- Inserting a single marginal costs its independent outside premium
plus a term quadratic in the mean, using the full scalar optimum. -/
theorem AddsOne.value_upper {Q P : Instance n} {j : Fin n} {d : ℝ}
    (h : AddsOne Q P j d) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0 < z) :
    optimalScalarValue P 1 z ≤ optimalScalarValue Q 1 z +
      (∫ u, outsidePremium Q hQ z hz j (P.law j) u ∂Instance.clocksLaw n) +
      (2*d^2/z^2)*(2*Q.totalFirstMoment/z+1)*P.totalFirstMoment := by
  have hres := evaluation_via_premiums Q P hQ hP {j}
    (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ h.zero)
    (fun k hk => h.outside _ (fun he => hk (Finset.mem_singleton.mpr he))) hz
  simp only [Finset.sum_singleton] at hres
  have hcmp : (∫ u, premium Q P hQ z hz u j ∂Instance.clocksLaw n) ≤
      ∫ u, outsidePremium Q hQ z hz j (P.law j) u ∂Instance.clocksLaw n := by
    refine integral_mono_of_nonneg ?_
      (integrable_outsidePremium Q hQ hz j (P.law j) (P.integrable_maximum_iff.mp hP j)
        (P.nonnegative j)) ?_
    · exact Eventually.of_forall fun u =>
        mul_nonneg (Policy.clockConditionalReach_nonnegative _ _ _ _ _) (positivePremium_nonnegative _ _ _)
    · filter_upwards [Instance.clocks_mem_unitInterval (n := n)] with u hu
      have hr := clock_reach_difference Q P hQ {j}
        (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ h.zero)
        (fun k hk => h.outside _ (fun he => hk (Finset.mem_singleton.mpr he))) hz u j (hu j).2
      exact mul_le_mul_of_nonneg_right hr.1 (positivePremium_nonnegative _ _ _)
  linarith only [h.regret hQ hP hz, hres, hcmp]

/-- A general comparison between two different sets of extra marginals.
The single new law is dominated in stop-loss order by the sum of the
old stop-loss transforms. Each removed coordinate has a zero marginal
in the outside design Q. -/
theorem one_slot_merge_bound (Q P R : Instance n) (j : Fin n) (D : Finset (Fin n))
    (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hR : Integrable Instance.maximum R.valuesLaw)
    (hzero : ∀ i ∈ D, Q.law i = Measure.dirac 0) (hout : ∀ i ∉ D, P.law i = Q.law i)
    (hnew : AddsOne Q R j (∑ i ∈ D, marginalMeans P i))
    (hdom : ∀ v : ℝ, 0 ≤ v → positivePremium (R.law j) 1 v ≤
      ∑ i ∈ D, positivePremium (P.law i) 1 v)
    {z : ℝ} (hz : 0 < z) :
    optimalScalarValue R 1 z ≤ optimalScalarValue P 1 z +
      (1/z + (2/z^2)*(2*Q.totalFirstMoment/z+1)*R.totalFirstMoment) *
      (∑ i ∈ D, marginalMeans P i)^2 := by
  have hi (i : Fin n) (_ : i ∈ D) :=
    integrable_outsidePremium Q hQ hz j (P.law i)
      (P.integrable_maximum_iff.mp hP i) (P.nonnegative i)
  have hcost : (∫ u, outsidePremium Q hQ z hz j (R.law j) u ∂Instance.clocksLaw n) ≤
      ∑ i ∈ D, ∫ u, outsidePremium Q hQ z hz i (P.law i) u ∂Instance.clocksLaw n := by
    have hswap (i : Fin n) (hiD : i ∈ D) := outsidePremium_swap Q hQ hz (hzero i hiD)
      hnew.zero (P.law i) (P.integrable_maximum_iff.mp hP i) (P.nonnegative i)
    rw [Finset.sum_congr rfl hswap, ← integral_finsetSum D hi]
    apply integral_mono (integrable_outsidePremium Q hQ hz j (R.law j)
      (R.integrable_maximum_iff.mp hR j) (R.nonnegative j)) (integrable_finsetSum D hi)
    intro u
    simp only [outsidePremium, ← Finset.mul_sum]
    have hnn : 0 ≤ designReach Q Q hQ z hz u j := Policy.clockConditionalReach_nonnegative _ _ _ _ _
    have hv : 0 ≤ designThreshold Q z u j :=
      Q.continuationAtArrival_nonnegative hQ zero_le_one hz.le _ _ _
    exact mul_le_mul_of_nonneg_left (hdom _ hv) hnn
  have hbefore := outsidePremium_sum_le Q P hQ hP D hzero hout hz
  have hafter := hnew.value_upper hQ hR hz
  simp only [div_eq_mul_inv] at hbefore hafter ⊢
  linarith only [hcost, hbefore, hafter]

end ProphetSecretary.FixedHorizon
