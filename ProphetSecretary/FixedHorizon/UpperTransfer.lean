import ProphetSecretary.FixedHorizon.UpperResponse
import ProphetSecretary.FixedHorizon.UpperGain
import ProphetSecretary.FixedHorizon.UpperCalibration
import ProphetSecretary.Model.DurationStability

/-!
# Transfer from the true optimizers to arbitrary design thresholds

When the empirical rule is forced to accept the cap it moves towards the true
stopping time, since the true optimizer always accepts that cap. This gives
a pathwise bound by the original empirical rule's error on the same trajectory.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def clippedRule (Q : Instance n) (z : ℝ) : Policy Unit n := forced Q z z 0

lemma clipped_action (Q : Instance n) (z : ℝ) (ω : World n Unit) (i : Fin n) :
    (clippedRule Q z).action ω.2.2 Finset.univ ω.1 ω.2.1 i = true ↔
      ω.1 i = 1 ∨ (0 < ω.1 i ∧ (fullRule Q z).action ω.2.2 Finset.univ ω.1 ω.2.1 i = true) := by
  simp only [Policy.action, clippedRule, forced, forcedThreshold, cappedHistoryThresholdPolicy,
    fullRule, thresholdPolicy, ite_self, decide_eq_true_eq]

lemma clipped_le_full (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 < z) (ω : World n Unit) (hu : ∀ j, ω.2.1 j < 1) :
    stop (clippedRule Q z) ω ≤ stop (fullRule Q z) ω := by
  apply Policy.stoppingTime_le_of_action_imp
  intro i _ hi
  refine (clipped_action Q z ω i).mpr (Or.inr ⟨?_,hi⟩)
  have h1 := Q.valueThreshold_positive hQ zero_lt_one hz (hu i)
    (unseen (history Finset.univ ω.1 ω.2.1 (ω.2.1 i))) i
  change decide (Q.valueThreshold 1 z _ _ _ ≤ _) = true at hi
  exact h1.trans_le (of_decide_eq_true hi)

lemma true_before_cap (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hM : P.expectedMaximum ≤ 1/64) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/2)
    (ω : World n Unit) (hu : ∀ j, 0 ≤ ω.2.1 j) (i : Fin n) (hcap : ω.1 i = 1) :
    stop (fullRule P z) ω ≤ ω.2.1 i := by
  apply Policy.stoppingTime_le_of_accepted
  apply (Policy.mem_accepted _ _ _ _ _ _).mpr
  refine ⟨Finset.mem_univ i, ?_⟩
  have hv := optimalScalarValue_le_benchmark P hP zero_le_one hz.le
  have hb := P.valueThreshold_le_initialValue hP zero_lt_one hz.le (hu i)
    (unseen (history Finset.univ ω.1 ω.2.1 (ω.2.1 i))) i
  change decide (P.valueThreshold 1 z _ _ _ ≤ _) = true
  apply decide_eq_true
  linarith only [hb,hv,hM,hz',hcap]

lemma clipping_improves_distance (P Q : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hM : P.expectedMaximum ≤ 1/64) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/2)
    (ω : World n Unit) (hu : ∀ j, ω.2.1 j ∈ Ico (0:ℝ) 1) :
    |stop (clippedRule Q z) ω - stop (fullRule P z) ω| ≤
      |stop (fullRule Q z) ω - stop (fullRule P z) ω| := by
  have hle := clipped_le_full Q hQ hz ω (fun j => (hu j).2)
  have hmin : min (stop (fullRule P z) ω) (stop (fullRule Q z) ω) ≤
      stop (clippedRule Q z) ω := by
    apply (Policy.le_stoppingTime_iff _ _ _ _ _ _).mpr
    refine ⟨(min_le_left _ _).trans (Policy.stoppingTime_le_one _ _ _ _ _), ?_⟩
    intro i hi
    have ha := ((Policy.mem_accepted _ _ _ _ _ _).mp hi).2
    rcases (clipped_action Q z ω i).mp ha with he | ⟨_,ha'⟩
    · exact (min_le_left _ _).trans (true_before_cap P hP hM hz hz' ω (fun j => (hu j).1) i he)
    · exact (min_le_right _ _).trans (Policy.stoppingTime_le_of_accepted _ _ _ _ _ i
        ((Policy.mem_accepted _ _ _ _ _ _).mpr ⟨Finset.mem_univ _,ha'⟩))
  rcases le_total (stop (fullRule P z) ω) (stop (fullRule Q z) ω) with h | h
  · rw [min_eq_left h] at hmin
    rw [abs_of_nonneg (sub_nonneg.mpr hmin), abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub_right hle _
  · rw [min_eq_right h] at hmin
    rw [le_antisymm hle hmin]

lemma forced_stop_of_survival (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z d s : ℝ} (hd : 0 ≤ d) (hz : d ≤ z) (ω : World n Unit)
    (hsurv : s < stop (clippedRule Q (z-d)) ω)
    {w : ℝ} (hw : z-d ≤ w) :
    stop (forced Q z w s) ω = stop (clippedRule Q w) ω := by
  let x := ω.1
  let u := ω.2.1
  let r := ω.2.2
  have ha (i : Fin n) : (forced Q z w s).action r Finset.univ x u i =
      (clippedRule Q w).action r Finset.univ x u i := by
    by_cases ht : u i ≤ s
    · have hnot : (clippedRule Q (z-d)).action r Finset.univ x u i ≠ true := by
        intro h
        have htime := (clippedRule Q (z-d)).stoppingTime_le_of_accepted r Finset.univ x u i
          (((clippedRule Q (z-d)).mem_accepted _ _ _ _ _).mpr ⟨Finset.mem_univ i,h⟩)
        exact not_lt_of_ge (htime.trans ht) hsurv
      have h1 := Q.cappedValueThreshold_mono_duration hQ none zero_lt_one
        (sub_nonneg.mpr hz) (show z-d ≤ z by linarith)
        (unseen (history Finset.univ x u (u i))) (u i) i
      have h2 := Q.cappedValueThreshold_mono_duration hQ none zero_lt_one
        (sub_nonneg.mpr hz) hw (unseen (history Finset.univ x u (u i))) (u i) i
      simp only [Policy.action, clippedRule, forced, forcedThreshold, cappedHistoryThresholdPolicy,
        if_pos ht, ite_self, Instance.cappedValueThreshold,
        Option.elim] at hnot h1 h2 ⊢
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => (hnot (decide_eq_true (h.imp_right fun hx => ⟨hx.1,h1.trans hx.2⟩))).elim,
        fun h => (hnot (decide_eq_true (h.imp_right fun hx => ⟨hx.1,h2.trans hx.2⟩))).elim⟩
    · simp only [Policy.action, clippedRule, forced, forcedThreshold, cappedHistoryThresholdPolicy,
        if_neg ht, ite_self]
  apply le_antisymm
  · apply Policy.stoppingTime_le_of_action_imp
    intro i _ h
    exact (ha i).trans h
  · apply Policy.stoppingTime_le_of_action_imp
    intro i _ h
    exact (ha i).symm.trans h

lemma transfer_pathwise (P Q : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hM : P.expectedMaximum ≤ 1/64)
    {z d s : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hz : d < z) (hzHi : z+d ≤ 1/2)
    (ω : World n Unit) (hu : ∀ j, ω.2.1 j ∈ Ico (0:ℝ) 1) :
    lateDifference P z d (2*s) ω -
      |stop (fullRule Q (z+d)) ω - stop (fullRule P (z+d)) ω| -
      (1+1/s) * |stop (fullRule Q (z-d)) ω - stop (fullRule P (z-d)) ω| ≤
      stop (forced Q z (z+d) s) ω - stop (forced Q z (z-d) s) ω := by
  let Δ := stop (forced Q z (z+d) s) ω - stop (forced Q z (z-d) s) ω
  have hsame (h : s < stop (clippedRule Q (z-d)) ω) :
      Δ = stop (clippedRule Q (z+d)) ω - stop (clippedRule Q (z-d)) ω := by
    unfold Δ
    rw [forced_stop_of_survival Q hQ hd hz.le ω h (show z-d ≤ z+d by linarith),
      forced_stop_of_survival Q hQ hd hz.le ω h le_rfl]
  have ha := late_duration_transfer (tMinus := stop (fullRule P (z-d)) ω) hs
    (show stop (fullRule P (z+d)) ω ≤ 1 from Policy.stoppingTime_le_one _ _ _ _ _)
    (sub_nonneg.mpr (forced_order Q hQ z s (sub_nonneg.mpr hz.le)
      (show z-d ≤ z+d by linarith) ω)) hsame
  have hp := clipping_improves_distance P Q hP hQ hM (show 0 < z+d by linarith) hzHi ω hu
  have hm := clipping_improves_distance P Q hP hQ hM (sub_pos.mpr hz) (by linarith) ω hu
  unfold lateDifference
  linarith only [ha,hp,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+1/s)]

end

end ProphetSecretary.FixedHorizon
