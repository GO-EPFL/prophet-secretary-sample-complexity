import ProphetSecretary.Model.RelativeTiltValue
import ProphetSecretary.Model.RelativeValueBands
import ProphetSecretary.Model.UnreachedBellmanLoss

/-!
# Base-policy losses under a likelihood perturbation

The action-loss band is proportional to the candidate value. Integrating its
independent clock gives a loss proportional to the candidate's first moment.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators

namespace ProphetSecretary.Model

open ProphetSecretary.Probability

set_option maxHeartbeats 1200000

variable {n : ℕ}

lemma relative_action_loss_le_band {y v q a : ℝ}
    (hy : 0 ≤ y) (hv : 0 ≤ v) (ha : 0 ≤ a) (ha4 : a ≤ 1 / 4)
    (hd : |q - v| ≤ a * v) :
    max y q - (if v ≤ y then y else q) ≤
      if |y - v| ≤ 2 * a * y then 2 * a * y else 0 := by
  have hd' := abs_le.mp hd
  have hprod : 0 ≤ a * y := mul_nonneg ha hy
  by_cases hbase : v ≤ y
  · rw [if_pos hbase]
    by_cases hnew : q ≤ y
    · rw [max_eq_left hnew, sub_self]
      split_ifs <;> positivity
    · have hq : y ≤ q := (not_le.mp hnew).le
      have hay := mul_le_mul_of_nonneg_left hbase ha
      have hband : |y - v| ≤ 2 * a * y := by
        rw [abs_of_nonneg (sub_nonneg.mpr hbase)]
        linarith
      rw [if_pos hband, max_eq_right hq]
      linarith
  · rw [if_neg hbase]
    have hy_v : y ≤ v := (not_le.mp hbase).le
    by_cases hnew : y ≤ q
    · rw [max_eq_right hnew, sub_self]
      split_ifs <;> positivity
    · have hq : q ≤ y := (not_le.mp hnew).le
      have hquarter := mul_le_mul_of_nonneg_right ha4 hv
      have htwo : v ≤ 2 * y := by nlinarith
      have hav : a * v ≤ 2 * a * y := by nlinarith [mul_le_mul_of_nonneg_left htwo ha]
      have hband : |y - v| ≤ 2 * a * y := by
        rw [abs_of_nonpos (sub_nonpos.mpr hy_v)]
        linarith
      rw [if_pos hband, max_eq_left hq]
      linarith

theorem Instance.continuationAtArrival_tilt_relative (P : Instance n)
    {H w c t : ℝ} (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
    (hw : 0 < w) (hc : 0 ≤ c)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
    (hm : ∀ i, ∫ x, h i x ∂P.law i = 0) (ht : |t| ≤ 1 / 4)
    (x u : Fin n → ℝ) (i : Fin n) :
    |(P.likelihoodWidePath h hh hb hm t).continuationAtArrival w c x u i -
      P.continuationAtArrival w c x u i| ≤ |t| * P.continuationAtArrival w c x u i := by
  let A := (unseen (history Finset.univ x u (u i))).erase i
  let Q := P.restrictTo A
  let g := fun j => h (stateEmbedding A j)
  have hg : ∀ j, Measurable (g j) := fun j => hh _
  have hgb : ∀ j, ∀ᵐ a ∂Q.law j, |g j a| ≤ 1 := fun j => hb _
  have hgm : ∀ j, ∫ a, g j a ∂Q.law j = 0 := fun j => hm _
  have hQ := Q.integrable_maximum_of_bounded (fun j => hbound (stateEmbedding A j))
  have hT := (Q.likelihoodWidePath g hg hgb hgm t).integrable_maximum_of_bounded
    (Q.likelihoodWidePath_bounded g hg hgb hgm t (fun j => hbound (stateEmbedding A j)))
  have hv := Q.optimalScalarValue_tilt_relative hQ g hg hgb hgm hw
    (mul_nonneg hc (le_max_left 0 (1 - u i))) ht hT
  change |optimalScalarValue ((P.likelihoodWidePath h hh hb hm t).restrictTo A) w _ -
    optimalScalarValue Q w _| ≤ _
  rw [P.likelihoodWidePath_restrictTo h hh hb hm t A]
  exact hv.trans (mul_le_mul_of_nonneg_left (sub_le_self _
    (mul_nonneg hc (le_max_left _ _))) (abs_nonneg t))

theorem Instance.basePolicy_tilt_localLoss_band (P : Instance n)
    {H w c t : ℝ} (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
    (hw : 0 < w) (hc : 0 ≤ c)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
    (hm : ∀ i, ∫ x, h i x ∂P.law i = 0) (ht : |t| ≤ 1 / 4)
    (x u : Fin n → ℝ) (i : Fin n) (hx : 0 ≤ x i) :
    let hP := P.integrable_maximum_of_bounded hbound
    (P.valuePolicy hP hw.le hc).rule.arrivalBellmanLoss
      (P.likelihoodWidePath h hh hb hm t) w c () x u i ≤
      if |w * x i - P.continuationAtArrival w c x u i| ≤ 2 * |t| * w * x i
        then 2 * |t| * w * x i else 0 := by
  dsimp only
  have hp := P.integrable_maximum_of_bounded hbound
  have hAct := P.valuePolicy_action_iff_continuation hp hw hc x u i
  unfold Policy.arrivalBellmanLoss
  simp only [hAct]
  simpa only [mul_assoc] using relative_action_loss_le_band (mul_nonneg hw.le hx)
    (P.continuationAtArrival_nonnegative hp hw.le hc x u i) (abs_nonneg t) ht
    (P.continuationAtArrival_tilt_relative hbound hw hc h hh hb hm ht x u i)

theorem Instance.basePolicy_tilt_localLoss_clock_bound (P : Instance n)
    {H w c t : ℝ} (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
    (hw : 0 < w) (hc : 0 < c)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
    (hm : ∀ i, ∫ x, h i x ∂P.law i = 0) (ht : |t| ≤ 1 / 4)
    (x u : Fin n → ℝ) (i : Fin n) (hx : 0 ≤ x i) :
    let hP := P.integrable_maximum_of_bounded hbound
    (∫ s, (P.valuePolicy hP hw.le hc.le).rule.arrivalBellmanLoss
      (P.likelihoodWidePath h hh hb hm t) w c () x (Function.update u i s) i
      ∂Instance.uniformClock) ≤
      16 * w * (2 * w * P.totalFirstMoment + c) / c * t ^ 2 * x i := by
  dsimp only
  let hP := P.integrable_maximum_of_bounded hbound
  let T := P.likelihoodWidePath h hh hb hm t
  let hT := T.integrable_maximum_of_bounded (P.likelihoodWidePath_bounded h hh hb hm t hbound)
  let π := P.valuePolicy hP hw.le hc.le
  let F : ℝ → ℝ := fun s => π.rule.arrivalBellmanLoss T w c () x (Function.update u i s) i
  let e := 2 * |t| * w * x i
  let g := P.candidateGap w c i (x i) u
  let E := ProphetSecretary.Analysis.thresholdBand g e
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hupdate (j : Fin n) : Measurable (fun s : ℝ => Function.update u i s j) := by
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact measurable_id
    · simpa only [Function.update_of_ne hj] using (measurable_const (a := u j))
  have hF : Measurable F := π.rule.measurable_arrivalBellmanLoss π.measurable_rule T hT hw hc.le
    (r := fun _ : ℝ => ()) (x := fun _ : ℝ => x)
    (u := fun s : ℝ => Function.update u i s)
    measurable_const (fun _ => measurable_const) hupdate i
  have hE : MeasurableSet E := ProphetSecretary.Analysis.measurableSet_thresholdBand
    (P.measurable_candidateGap hP hw.le hc.le i (x i) u) e
  have hdom : ∀ᵐ s ∂Instance.uniformClock, F s ≤ E.indicator (fun _ => e) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hd := P.basePolicy_tilt_localLoss_band hbound hw hc.le h hh hb hm ht
      x (Function.update u i s) i hx
    change F s ≤ if |w * x i - P.continuationAtArrival w c x (Function.update u i s) i| ≤ e then e else 0 at hd
    rw [← P.candidateGap_eq_replacedAcceptanceGap w c i x u s] at hd
    by_cases hg : |g s| ≤ e
    · rw [Set.indicator_of_mem (show s ∈ E from ⟨hs, hg⟩)]
      exact hd.trans_eq (if_pos hg)
    · rw [Set.indicator_of_notMem (show s ∉ E from fun hmem => hg hmem.2)]
      exact hd.trans_eq (if_neg hg)
  have hi : Integrable F Instance.uniformClock := by
    apply Integrable.of_bound hF.aestronglyMeasurable e
    filter_upwards [hdom] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (π.rule.arrivalBellmanLoss_nonnegative T w c () x _ i)]
    exact hs.trans (by by_cases hs : s ∈ E <;> simp [hs, he])
  have hint := integral_mono_ae hi ((integrable_const e).indicator hE) hdom
  rw [integral_indicator_const e hE, smul_eq_mul] at hint
  have hmeasure : Instance.uniformClock.real E = volume.real E := by
    have hsubset : E ⊆ Icc (0 : ℝ) 1 := fun _ hs => hs.1
    rw [Instance.uniformClock, measureReal_restrict_apply hE, inter_eq_left.mpr hsubset]
  rw [hmeasure] at hint
  by_cases hx0 : 0 < x i
  · have hehalf : e ≤ w * x i / 2 := by dsimp [e]; nlinarith [mul_pos hw hx0]
    have hS := P.totalFirstMoment_nonnegative
    have hvol := P.candidateGap_relativeBand_volume hP hw hc hx0 hehalf i u
    have hvol' := ENNReal.toReal_le_of_le_ofReal
      (show 0 ≤ 2 * e / (c * w * x i / (2 * (2 * w * P.totalFirstMoment + c))) by positivity) hvol
    have hmul := mul_le_mul_of_nonneg_right hvol' he
    apply hint.trans (hmul.trans_eq _)
    dsimp [e]
    rw [← sq_abs t]
    field_simp [hw.ne', hc.ne', hx0.ne', (show 2 * w * P.totalFirstMoment + c ≠ 0 by positivity)]
    ring
  · have hzero : x i = 0 := le_antisymm (not_lt.mp hx0) hx
    have hezero : e = 0 := by simp [e, hzero]
    simpa only [hezero, mul_zero, hzero] using hint

end ProphetSecretary.Model
