import ProphetSecretary.Model.IntervalScalarRatio
import Mathlib.Tactic.Linarith

/-!
# Reward and terminal errors for discrete calibration

The interval scalar ratio absorbs the duration target. The only extra
left-endpoint cost is paid by the reward boundary gap. At the final
sentinel the reported-duration shortfall is quadratic in the calibration
error, since the last policy has reported mean at least fifteen sixteenths.
-/

open MeasureTheory Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n : ℕ}

/-- `eq:calibration-master`, with the possible left-category delay kept
explicit until the reward endpoint pays for it. -/
theorem discreteCalibration_reward_master (P : Instance n) (π : RandomizedPolicy n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi z μ r g ξ δ e : ℝ}
    (hlo : 0<lo) (hz : z∈Icc lo hi) (hM : P.expectedMaximum≤1) (hμ : μ≤P.expectedMaximum)
    (hδ : 0≤δ)
    (hRegret : optimalScalarValue P 1 z-π.scalarObjective P 1 z≤r)
    (hTime : π.expectedDuration P≤P.intervalScalarRatio lo hi+g+ξ+δ+e)
    (hEndpoint : z*e≤(μ/2)*normalizedScalarGap P (1/(1+z))) :
    (μ/2)*normalizedScalarGap P (1/(1+z))-r-z*(g+ξ)-hi*δ≤
      π.expectedReward P-optimalCompetitiveRatio*P.expectedMaximum := by
  have hz0 := (hlo.trans_le hz.1).le
  have hAbsorb := P.intervalRatio_gap_absorption hP hlo hz hM hμ
  have hEq := π.reward_gap_duration_identity P hP hz0
  have hT := mul_le_mul_of_nonneg_left hTime hz0
  have hd := mul_le_mul_of_nonneg_right hz.2 hδ
  linarith only [hAbsorb,hEq,hRegret,hT,hEndpoint,hd]

/-- The exceptional left category costs at most the lower coefficient;
the quantitative reward endpoint gap pays for it. -/
lemma discreteCalibration_left_cost {lo μ F e : ℝ} (he : e≤1) (hlo : 0≤lo)
    (hSlack : lo≤(μ/2)*F) : lo*e≤(μ/2)*F := by
  have h : lo*e≤lo := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hlo
  exact h.trans hSlack

/-- The final sentinel has a quadratic, rather than constant, loss. -/
lemma discreteCalibration_terminal_shortfall {ρ T t : ℝ}
    (hρ : ρ≤3/4) (ht : 15/16≤t) (hT : T≤1) :
    T-t≤2*(T-ρ)^2 := by
  by_cases h : T≤t
  · exact (sub_nonpos.mpr h).trans (by positivity)
  · have hp : 3/16≤T-ρ := by linarith only [hρ,ht,not_le.mp h]
    have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/16) hp
    nlinarith only [hsq,ht,hT]

end ProphetSecretary.Statistics.Calibration
