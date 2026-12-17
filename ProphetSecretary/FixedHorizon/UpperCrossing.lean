import ProphetSecretary.FixedHorizon.UpperDeletion

/-!
# Localizing a disagreement to the initial tail or a large deletion cost

The outer integration will be over full trajectories and the inner one over
a replacement candidate clock. The original clock is only used to bound
the independent deletion cost, which can include an extra nonnegative row.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def earlyCrossing (P : Instance n) (z d t : ℝ) (i : Fin n) : Set (World n Unit) :=
  {ω | ω.2.1 i ≤ t ∧ P.continuationAtArrival 1 (z-d) ω.1 ω.2.1 i ≤ ω.1 i ∧
    ω.1 i < P.continuationAtArrival 1 (z+d) ω.1 ω.2.1 i}

lemma measurable_earlyCrossing (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z d : ℝ} (hd : 0 ≤ d) (hz : d < z) (t : ℝ) (i : Fin n) :
    MeasurableSet (earlyCrossing P z d t i) := by
  have hV (a : ℝ) (ha : 0 ≤ a) :
      Measurable (fun ω : World n Unit => P.continuationAtArrival 1 a ω.1 ω.2.1 i) :=
    P.measurable_continuationAtArrival hP zero_lt_one ha (fun j => by fun_prop)
      (fun j => by fun_prop) i
  exact (measurableSet_le ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    measurable_const).inter ((measurableSet_le (hV _ (by linarith))
      ((measurable_pi_apply i).comp measurable_fst)).inter
      (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) (hV _ (by linarith))))

lemma outside_weight_error (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z z' : ℝ} (hz : 0 ≤ z) (hz' : 0 ≤ z') (u : Fin n → ℝ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |outsideContinuation P z i u t - outsideContinuation P z' i u t| ≤ |z-z'| := by
  let A := otherUnseen u i t
  have h0 := sub_nonneg.mpr ht.2
  have h1 := sub_le_self (1:ℝ) ht.1
  have hcmp := optimalScalarValue_durationWeight_lipschitz (P.restrictTo A)
    (P.restrictTo_integrable_maximum _ hP) zero_le_one (mul_nonneg hz h0) (mul_nonneg hz' h0)
  rw [outsideContinuation, outsideContinuation, max_eq_right h0]
  apply hcmp.trans
  rw [← sub_mul, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

lemma initial_after_deletion (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z : ℝ} (hz : 0 ≤ z) (u : Fin n → ℝ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    initial P z i ≤ outsideContinuation P z i u t + z*t + removedMass P t u := by
  have hdel := deleted_threshold P hP hz u i t
  have h0 := sub_nonneg.mpr ht.2
  have hcmp := optimalScalarValue_durationWeight_lipschitz (P.restrictTo (otherUnseen u i t))
    (P.restrictTo_integrable_maximum _ hP) zero_le_one hz (mul_nonneg hz h0)
  rw [show z - z*(1-t) = z*t by ring, abs_of_nonneg (mul_nonneg hz ht.1)] at hcmp
  rw [outsideContinuation, max_eq_right h0, Instance.continuationValue]
  linarith only [hdel, (abs_le.mp hcmp).2]

lemma crossing_localization (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z d t h a : ℝ} (ha : 0 < a) (haz : a ≤ z) (hd : 0 ≤ d) (hda : d ≤ a/2)
    (ht : t ≤ 1/2) (hsmall : d + z*t ≤ h/2)
    (i : Fin n) (ω : World n Unit) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (he : Instance.replaceClock i (ω,v) ∈ earlyCrossing P z d t i) :
    a/4 ≤ ω.1 i ∧ |P.candidateGap 1 z i (ω.1 i) ω.2.1 v| ≤ d ∧
      (upperCut P z h i < ω.1 i ∨ h/2 ≤ removedMass P t ω.2.1) := by
  have hz : 0 < z := by linarith
  have hzd : 0 < z-d := by linarith
  have hzd' : 0 < z+d := by linarith
  change (Function.update ω.2.1 i v) i ≤ t ∧
    P.continuationAtArrival 1 (z-d) ω.1 (Function.update ω.2.1 i v) i ≤ ω.1 i ∧
    ω.1 i < P.continuationAtArrival 1 (z+d) ω.1 (Function.update ω.2.1 i v) i at he
  rw [Function.update_self, continuationAtArrival_update, continuationAtArrival_update] at he
  have hf := outsideContinuation_floor P hP hzd i ω.2.1 v hv
  have h1 := outside_weight_error P hP hz.le hzd.le ω.2.1 i hv
  have h2 := outside_weight_error P hP hz.le hzd'.le ω.2.1 i hv
  rw [show z - (z-d) = d by ring, abs_of_nonneg hd] at h1
  rw [show z - (z+d) = -d by ring, abs_neg, abs_of_nonneg hd] at h2
  refine ⟨?_, ?_, ?_⟩
  · have hm := mul_le_mul (show a/2 ≤ z-d by linarith)
      (show 1/2 ≤ 1-v by linarith [he.1]) (by norm_num) hzd.le
    linarith only [hm, hf, he.2.1]
  · change |1 * ω.1 i - outsideContinuation P z i ω.2.1 v| ≤ d
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).2,he.2.1],
      by linarith only [(abs_le.mp h2).1,he.2.2]⟩
  · by_cases hm : h/2 ≤ removedMass P t ω.2.1
    · exact Or.inr hm
    left
    have hdel := initial_after_deletion P hP hz.le ω.2.1 i hv
    have htime := mul_le_mul_of_nonneg_left he.1 hz.le
    have hm' := removedMass_mono P ω.2.1 he.1
    unfold upperCut
    linarith only [hsmall, hm, hm', htime, hdel, (abs_le.mp h1).2, he.2.1]

def bandConstant (a S : ℝ) : ℝ := 16 * (2*S+1) / a^2

lemma bandConstant_pos {a S : ℝ} (ha : 0 < a) (hS : 0 ≤ S) : 0 < bandConstant a S := by
  unfold bandConstant
  positivity

lemma early_crossing_width (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z d a S : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : z ≤ 1) (hS : P.totalFirstMoment ≤ S)
    (hd : 0 ≤ d) (hda : d ≤ a/8) (i : Fin n) (u : Fin n → ℝ) {x : ℝ} (hx : a/4 ≤ x) :
    volume (Analysis.thresholdBand (P.candidateGap 1 z i x u) d) ≤
      ENNReal.ofReal (bandConstant a S * d) := by
  have hz0 := ha.trans_le haz
  have hx0 : 0 < x := by linarith
  have h := P.candidateGap_relativeBand_volume hP zero_lt_one hz0 hx0
    (show d ≤ 1*x/2 by linarith) i u
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hS0 := P.totalFirstMoment_nonnegative
  have hS' := hS0.trans hS
  unfold bandConstant
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h1 := mul_le_mul (show a ≤ z by linarith) hx (by positivity) hz0.le
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * (2*S+1) * d)
  have h3 := mul_le_mul_of_nonneg_right (show 2*P.totalFirstMoment+z ≤ 2*S+1 by linarith)
    (by positivity : 0 ≤ 4*d*a^2)
  linarith only [h2,h3]

end

end ProphetSecretary.FixedHorizon
