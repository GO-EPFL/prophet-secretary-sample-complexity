import ProphetSecretary.FixedHorizon.HybridBand
import ProphetSecretary.FixedHorizon.UpperSelected

/-! # A local comparison for the action actually taken by the count rule -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n : ℕ}

lemma relative_loss {x v u a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ha' : a ≤ 1/2) (h : |v-u| ≤ a/4 * v) (b : Bool) :
    max x v - (if b then x else v) ≤
      2*(max x u - (if b then x else u)) +
        if |x-v| ≤ a*x then a*x else 0 := by
  have hxu : 0 ≤ max x u - (if b then x else u) := by
    split <;> simp
  by_cases h' : |x-v| ≤ a*x
  · rw [if_pos h']
    have h1 := (abs_le.mp h').1
    have h2 := (abs_le.mp h').2
    have hv : max x v - (if b then x else v) ≤ a*x := by
      rcases le_total x v with hle|hle
      · rw [max_eq_right hle]
        split <;> linarith only [h1,mul_nonneg ha hx]
      · rw [max_eq_left hle]
        split <;> linarith only [h2,mul_nonneg ha hx]
    linarith only [hxu,hv]
  · rw [if_neg h']
    have hsmall : a/2 * v ≤ |x-v| := by
      have hh := mul_le_mul_of_nonneg_left (show v ≤ x+|x-v| by
        linarith only [(neg_le_abs (x-v))]) ha
      have ht := mul_le_mul_of_nonneg_right ha' (abs_nonneg (x-v))
      linarith only [hh,ht,lt_of_not_ge h',abs_nonneg (x-v)]
    have hh := abs_le.mp h
    rcases le_total x v with hv|hv
    · rw [abs_of_nonpos (sub_nonpos.mpr hv)] at hsmall
      rw [max_eq_right hv]
      split <;>
        linarith only [hxu,hh.2,hsmall,le_max_right x u]
    · rw [abs_of_nonneg (sub_nonneg.mpr hv)] at hsmall
      rw [max_eq_left hv]
      split <;>
        linarith only [hxu,hh.1,hsmall,le_max_left x u]

lemma arrival_relative_change (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z w d : ℝ} (hz : 0 < z) (hw : 0 ≤ w) (hd : |z-w| ≤ d)
    (x u : Fin n → ℝ) (i : Fin n) :
    |P.continuationAtArrival 1 z x u i - P.continuationAtArrival 1 w x u i| ≤
      (4*d/z)/4 * P.continuationAtArrival 1 z x u i := by
  let A := (unseen (history Finset.univ x u (u i))).erase i
  let m := max 0 (1-u i)
  have hm : 0 ≤ m := le_max_left _ _
  have h := optimalScalarValue_durationWeight_lipschitz (P.restrictTo A)
    (P.restrictTo_integrable_maximum _ hP) zero_le_one (mul_nonneg hz.le hm) (mul_nonneg hw hm)
  rw [← sub_mul,abs_mul,abs_of_nonneg hm] at h
  have hv : z*m ≤ P.continuationAtArrival 1 z x u i :=
    P.durationWeight_le_continuationValue hP A hm zero_le_one hz.le
  apply h.trans
  have h0 := (abs_nonneg _).trans hd
  have ha := mul_le_mul_of_nonneg_left hv (show 0 ≤ (4*d/z)/4 by positivity)
  exact (mul_le_mul_of_nonneg_right hd hm).trans
    ((le_of_eq (by field_simp : d*m = (4*d/z)/4*(z*m))).trans ha)

lemma clipped_loss (P Q : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hM : P.expectedMaximum ≤ 1/64)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/2)
    (x u : Fin n → ℝ) (i : Fin n) (hu : u i ∈ Ico (0:ℝ) 1) :
    (clippedRule Q z).arrivalBellmanLoss P 1 z () x u i ≤
      (fullRule Q z).arrivalBellmanLoss P 1 z () x u i := by
  by_cases hc : x i = 1
  · have hv := (P.continuationAtArrival_le_initial hP zero_le_one hz.le x u i hu.1).trans
      (optimalScalarValue_le_benchmark P hP zero_le_one hz.le)
    have hact := (clipped_action Q z (x,u,()) i).mpr (Or.inl hc)
    change (clippedRule Q z).action () _ x u i = true at hact
    have hle : P.continuationAtArrival 1 z x u i ≤ 1*x i := by linarith only [hv,hM,hz',hc]
    apply le_trans _ ((fullRule Q z).arrivalBellmanLoss_nonnegative P 1 z () x u i)
    simp only [Policy.arrivalBellmanLoss, hact, if_true, max_eq_left hle, sub_self, le_refl]
  have heq : (clippedRule Q z).action () Finset.univ x u i = (fullRule Q z).action () Finset.univ x u i := by
    apply Bool.eq_iff_iff.mpr
    change (clippedRule Q z).action (x,u,()).2.2 _ (x,u,()).1 (x,u,()).2.1 i = true ↔ _
    rw [clipped_action Q z (x,u,()) i]
    constructor
    · rintro (h|⟨_,h⟩)
      · exact (hc h).elim
      · exact h
    · intro h
      refine Or.inr ⟨?_,h⟩
      have ht := Q.valueThreshold_positive hQ zero_lt_one hz hu.2
        (unseen (history Finset.univ x u (u i))) i
      exact ht.trans_le (of_decide_eq_true h)
  unfold Policy.arrivalBellmanLoss
  rw [heq]

end ProphetSecretary.FixedHorizon
