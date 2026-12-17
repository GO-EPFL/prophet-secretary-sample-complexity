import ProphetSecretary.Model.TopRankSet
import ProphetSecretary.Probability.EligibleValueScore

/-!
# Finite centered scores from the top ranks

Centering the eligible normalized values gives scores bounded by one.
Their total second moment is bounded by the expected eligible count,
uniformly over the number of identities and all atomic distributions.
-/

open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

noncomputable def Instance.topRankScore (P : Instance n) (H a : ℝ) (j : ℕ) (i : Fin n) : ℝ → ℝ :=
  eligibleValueScore (P.law i) H (upperRankSegment a j i)

lemma Instance.topRankScore_measurable (P : Instance n) (H a : ℝ) (j : ℕ) (i : Fin n) :
    Measurable (P.topRankScore H a j i) :=
  measurable_eligibleValueScore (P.law i) H (measurableSet_upperRankSegment a j i)

lemma Instance.topRankScore_mean (P : Instance n) (H a : ℝ) (j : ℕ) (i : Fin n) :
    (∫ x,P.topRankScore H a j i x ∂P.law i)=0 :=
  eligibleValueScore_mean (P.law i) H (measurableSet_upperRankSegment a j i)

lemma Instance.topRankScore_bound (P : Instance n) (H a : ℝ) (j : ℕ) (i : Fin n) (x : ℝ) :
    |P.topRankScore H a j i x|≤1 :=
  eligibleValueScore_abs_le_one (P.law i) H (measurableSet_upperRankSegment a j i) x

lemma Instance.topRankScore_antitone (P : Instance n) {H : ℝ} (hH : 0<H) (a : ℝ) (j : ℕ) (i : Fin n) :
    Antitone (P.topRankScore H a j i) :=
  eligibleValueScore_antitone (P.law i) hH (upperRankSegment_upward a j i)

lemma Instance.topRankScore_information_le (P : Instance n) (H a : ℝ) (j : ℕ) :
    (∑ i,∫ x,(P.topRankScore H a j i x)^2 ∂P.law i)≤
      ∑ i,(P.law i).real (upperRankSegment a j i) :=
  Finset.sum_le_sum (fun i _ => eligibleValueScore_secondMoment_le (P.law i) H
    (measurableSet_upperRankSegment a j i))

/-- The same rank segment supplies the miss probability and a dimension-free
information budget for the explicit finite scores. -/
theorem Instance.exists_topRankScores (P : Instance n) (H : ℝ) {d B : ℝ} (hB : 0<B) :
    ∃ (a : ℝ) (j : ℕ), d≤a ∧ j≤n ∧
      (∀ i,Measurable (P.topRankScore H a j i)) ∧
      (∀ i x,|P.topRankScore H a j i x|≤1) ∧
      (∀ i,(∫ x,P.topRankScore H a j i x ∂P.law i)=0) ∧
      (∑ i,∫ x,(P.topRankScore H a j i x)^2 ∂P.law i)≤B+1 ∧
      P.valuesLaw.real {x | d<Instance.maximum x ∧ ∃ i,ProphetWins x i ∧ x i∉upperRankSegment a j i}≤Real.exp (-B) := by
  obtain ⟨a,j,hda,hjn,_hSub,hCount,_hLo,hMiss⟩ := P.exists_topRankSet hB
  exact ⟨a,j,hda,hjn,P.topRankScore_measurable H a j,P.topRankScore_bound H a j,
    P.topRankScore_mean H a j,(P.topRankScore_information_le H a j).trans hCount,hMiss⟩

end ProphetSecretary.Model
