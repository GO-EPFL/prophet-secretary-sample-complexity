import ProphetSecretary.FixedHorizon.CompressionCensor
import ProphetSecretary.Model.TopRankSet

/-!
Censoring outside a segment of expected count at most m+1 loses at
most exp(-m) in the expected maximum and in the normalized scalar gap.
Choosing this larger segment than the logarithmic one in the paper
gives the same bounded-first-moment conclusion for large m.
-/

open MeasureTheory Set
open scoped Classical ENNReal

namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

theorem exists_rank_censored (P : Instance n)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) {B : ℝ} (hB : 0 < B) :
    ∃ Q : Instance n, (∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) ∧ Q.positiveCount ≤ B+1 ∧
       P.expectedMaximum - Real.exp (-B) ≤ Q.expectedMaximum ∧
       normalizedScalarGap Q w ≤ normalizedScalarGap P w + Real.exp (-B) := by
  obtain ⟨a,j,_,_,_,hcount,_,hmiss⟩ := P.exists_topRankSet (d := 0) hB
  let E := fun i : Fin n => upperRankSegment a j i
  have hE : ∀ i, MeasurableSet (E i) := measurableSet_upperRankSegment a j
  refine ⟨censored P E hE, censored_bounded P hcap E hE,
    (positiveCount_censored_le P E hE).trans hcount, ?_, ?_⟩
  · exact (sub_le_sub_left hmiss P.expectedMaximum).trans
      (censored_expectedMaximum_lower P hcap E hE)
  · exact (censored_gap_le P hcap E hE hw).trans (add_le_add le_rfl hmiss)

lemma exp_neg_le_four_div_sq {B : ℝ} (hB : 0 < B) :
    Real.exp (-B) ≤ 4 / B^2 := by
  rw [Real.exp_neg, ← one_div]
  have hhalf : B/2 ≤ Real.exp (B/2) :=
    by linarith only [Real.add_one_le_exp (B/2)]
  have hsquare := mul_self_le_mul_self (show 0 ≤ B/2 by positivity) hhalf
  rw [← Real.exp_add, add_halves] at hsquare
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith only [hsquare]

theorem rank_censor_at_budget (P : Instance n)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hmaximum : 1/4 ≤ P.expectedMaximum) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    {m : ℕ} (hm : (100:ℝ) ≤ m)
    (hgap : normalizedScalarGap P w ≤ 1/(m:ℝ)^2) :
    ∃ Q : Instance n, (∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) ∧ Q.positiveCount ≤ (m:ℝ)+1 ∧
       1/8 ≤ Q.expectedMaximum ∧ normalizedScalarGap Q w ≤ 5/(m:ℝ)^2 := by
  have hm0 : 0 < (m:ℝ) := by linarith only [hm]
  obtain ⟨Q,hQ,hL,hM,hG⟩ := exists_rank_censored P hcap hw hm0
  have hexp := exp_neg_le_four_div_sq hm0
  refine ⟨Q,hQ,hL,?_,?_⟩
  · have hsmall : 4/(m:ℝ)^2 ≤ 1/8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hm]
    linarith only [hM,hmaximum,hexp,hsmall]
  · exact hG.trans ((add_le_add hgap hexp).trans_eq (by ring))

end ProphetSecretary.FixedHorizon
