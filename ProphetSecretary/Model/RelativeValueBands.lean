import ProphetSecretary.Model.ScalarBands
import ProphetSecretary.Model.RewardDuration
import ProphetSecretary.Model.TruncatedReward
import ProphetSecretary.Analysis.BandSlopeVolume

/-!
# Candidate-clock bands proportional to the candidate's value

Inside a relative band, the later continuation is at least half the weighted
candidate value. Its own optimal policy supplies a horizon support line whose
duration is controlled by the first moment, independently of the instance size.
-/

open MeasureTheory Set
open scoped Classical ENNReal

namespace ProphetSecretary.Model

variable {n : ℕ}

theorem Instance.candidateGap_relativeBand_slope (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c x e : ℝ}
    (hw : 0 < w) (hc : 0 < c) (_hx : 0 < x) (he : e ≤ w * x / 2)
    (i : Fin n) (u : Fin n → ℝ) :
    ProphetSecretary.Analysis.SlopeLowerBoundOn (P.candidateGap w c i x u)
      (c * w * x / (2 * (2 * w * P.totalFirstMoment + c)))
      (ProphetSecretary.Analysis.thresholdBand (P.candidateGap w c i x u) e) := by
  intro t ht s hs hts
  let A := otherUnseen u i t
  let B := otherUnseen u i s
  let Q := P.restrictTo B
  have hQ := P.restrictTo_integrable_maximum B hP
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.1.2
  have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.1.2
  have hs1 : 1 - s ≤ 1 := sub_le_self 1 hs.1.1
  have hgap : P.candidateGap w c i x u s ≤ e :=
    (le_abs_self _).trans (show |P.candidateGap w c i x u s| ≤ e from hs.2)
  have hlevel : w * x / 2 ≤ optimalScalarValue Q w (c * (1 - s)) := by
    dsimp [Instance.candidateGap] at hgap
    rw [max_eq_right hs0] at hgap
    change w * x - optimalScalarValue Q w (c * (1 - s)) ≤ e at hgap
    linarith
  let π := Q.valuePolicy hQ hw.le (mul_nonneg hc.le hs0)
  have hv := Q.valuePolicy_value_le_duration hQ hw (mul_nonneg hc.le hs0)
  have hT := π.expectedDuration_nonnegative Q
  have hmean : Q.totalFirstMoment ≤ P.totalFirstMoment := P.totalFirstMoment_restrictTo_le B
  have hcoef : 2 * w * Q.totalFirstMoment + c * (1 - s) ≤
      2 * w * P.totalFirstMoment + c := by nlinarith
  have hv' : w * x / 2 ≤ π.expectedDuration Q * (2 * w * P.totalFirstMoment + c) :=
    hlevel.trans (hv.trans (mul_le_mul_of_nonneg_left hcoef hT))
  have hS := P.totalFirstMoment_nonnegative
  have hden : 0 < 2 * w * P.totalFirstMoment + c :=
    add_pos_of_nonneg_of_pos (by positivity) hc
  have hdur : w * x / (2 * (2 * w * P.totalFirstMoment + c)) ≤ π.expectedDuration Q := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hden)).mpr
    nlinarith
  have hsupp := Q.remainingHorizon_support hQ hw hc.le ht0 hs0
  have hm := P.optimalScalarValue_restrictTo_mono hP (otherUnseen_antitone u i hts)
    hw.le (mul_nonneg hc.le ht0)
  change P.continuationValue B (1 - t) w c ≤ P.continuationValue A (1 - t) w c at hm
  have hmul := mul_le_mul_of_nonneg_left hdur (mul_nonneg hc.le (sub_nonneg.mpr hts))
  unfold Instance.candidateGap
  rw [max_eq_right ht0, max_eq_right hs0]
  change (c * w * x / (2 * (2 * w * P.totalFirstMoment + c))) * (s - t) ≤
    (w * x - P.continuationValue B (1 - s) w c) -
      (w * x - P.continuationValue A (1 - t) w c)
  change P.continuationValue B (1 - s) w c + c * ((1 - t) - (1 - s)) *
    π.expectedDuration Q ≤ P.continuationValue B (1 - t) w c at hsupp
  have heq : c * (s - t) * (w * x / (2 * (2 * w * P.totalFirstMoment + c))) =
      (c * w * x / (2 * (2 * w * P.totalFirstMoment + c))) * (s - t) := by ring
  rw [heq] at hmul
  linarith

theorem Instance.candidateGap_relativeBand_volume (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c x e : ℝ}
    (hw : 0 < w) (hc : 0 < c) (hx : 0 < x) (he : e ≤ w * x / 2)
    (i : Fin n) (u : Fin n → ℝ) :
    volume (ProphetSecretary.Analysis.thresholdBand (P.candidateGap w c i x u) e) ≤
      ENNReal.ofReal (2 * e / (c * w * x / (2 * (2 * w * P.totalFirstMoment + c)))) := by
  have hS := P.totalFirstMoment_nonnegative
  exact ProphetSecretary.Analysis.volume_thresholdBand_le_of_bandSlope (by positivity)
    (P.candidateGap_relativeBand_slope hP hw hc hx he i u)

end ProphetSecretary.Model
