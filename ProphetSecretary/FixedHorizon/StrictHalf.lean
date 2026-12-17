import ProphetSecretary.FixedHorizon.StrictHalfTies
import ProphetSecretary.FixedHorizon.StrictHalfThreshold

/-! A strict numerical separation from the no-sample benchmark. -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open Model

namespace StrictHalf

lemma sparse_case {n : ℕ} (P : Instance n) (hP : P.HasPositiveFiniteMaximum)
    (hcount : P.tailCount 0 ≤ 9/10) :
    (51/100)*P.expectedMaximum ≤ optimalScalarValue P 1 0 := by
  let t := P.expectedMaximum/20
  have ht : 0 < t := div_pos hP.2 (by norm_num)
  have htail : (∑ i, (P.law i).real (Ici t)) ≤ 9/10 := by
    apply le_trans _ hcount
    unfold Instance.tailCount
    exact Finset.sum_le_sum fun i _ =>
      measureReal_mono (μ := P.law i) (show Ici t ⊆ Ioi 0 from fun _ h => ht.trans_le h)
  have hc := sparse_threshold_bound P hP.1 htail
  have hprob : P.valuesLaw.real {x | ∀ i, x i < t} ≤ 1 := measureReal_le_one
  have hfirst := mul_nonneg ht.le (sub_nonneg.mpr hprob)
  have hmax := P.expectedMaximum_le_threshold_add_excess hP.1 ht.le
  unfold t at hc hfirst hmax
  linarith only [hc,hfirst,hmax,hP.2]

lemma dense_case {n : ℕ} (P : Instance n) (hP : P.HasPositiveFiniteMaximum)
    (hcount : 9/10 < P.tailCount 0) :
    (51/100)*P.expectedMaximum ≤ optimalScalarValue P 1 0 := by
  obtain ⟨Q,t,ht,hQ,hdom,he,hex⟩ := exists_thinned P hP.1 hcount
  apply le_trans _ (Q.optimalScalarValue_mono_stopLoss P hQ hP.1 hdom zero_lt_one le_rfl)
  have hQval := sparse_threshold_bound Q hQ he.le
  simp_rw [hex] at hQval
  have hfirst := mul_le_mul_of_nonneg_left (activation_lower Q he) ht.le
  have hmax := P.expectedMaximum_le_threshold_add_excess hP.1 ht.le
  have hnonneg : 0 ≤ ∑ i, P.excessMean t i :=
    Finset.sum_nonneg fun i _ => P.excessMean_nonnegative t i
  linarith only [hQval,hfirst,hmax,hnonneg]

end StrictHalf

theorem strict_ratio_lower : (51:ℝ)/100 ≤ optimalCompetitiveRatio := by
  apply le_csInf competitiveRatios_nonempty
  rintro _ ⟨n,P,hP,rfl⟩
  apply (le_div_iff₀ hP.2).mpr
  rcases le_or_gt (P.tailCount 0) (9/10) with h | h
  · exact StrictHalf.sparse_case P hP h
  · exact StrictHalf.dense_case P hP h

theorem half_lt_optimalCompetitiveRatio : (1:ℝ)/2 < optimalCompetitiveRatio :=
  lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 51/100) strict_ratio_lower

end ProphetSecretary.FixedHorizon
