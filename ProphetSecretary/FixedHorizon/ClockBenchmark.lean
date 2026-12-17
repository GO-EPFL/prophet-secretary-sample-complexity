import ProphetSecretary.FixedHorizon.ClockCost
import ProphetSecretary.FixedHorizon.RareValues

/-! # The same clock estimate controls the full-information benchmark -/
open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

theorem horizon_of_clockControl {n N : ℕ} (P : Instance n) (hN : 0 < N)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {w K : ℝ} (hw : w ∈ Icc (1/8:ℝ) (7/8)) (hK : 0 ≤ K)
    (hD : ClockControl P N w K) :
    horizonRatio (n+N) - optimalCompetitiveRatio ≤
      8 * (normalizedScalarGap P w + K/N) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hw0 : 0 < w := by linarith only [hw.1]
  have hc : 0 < 1-w := by linarith only [hw.2]
  let z := (1-w)/w
  have hz : 0 < z := div_pos hc hw0
  have he : w * z = 1-w := by unfold z; field_simp
  have hzero (π : RandomizedPolicy (n+N)) :
      π.expectedReward (P.appendZeros N) + z * extraReach P π ≤
        (optimalScalarValue P w (1-w)+K/N)/w := by
    have hr := scalarObjective_le_optimal π.simulateZeros P hP hw0.le hc.le
    have h := (average_reach_sub_simulated_duration_le P π hN).trans (hD π)
    change extraReach P π - _ ≤ _ at h
    have hg := mul_le_mul_of_nonneg_left h hc.le
    have hk := mul_le_of_le_one_left (add_nonneg
      (div_nonneg (sub_nonneg.mpr hr) (by norm_num : (0:ℝ) ≤ 4)) (div_nonneg hK (Nat.cast_nonneg N)))
      (show 1-w ≤ 1 by linarith)
    have hs := π.simulateZeros.scalarObjective_eq P hP w (1-w)
    rw [π.simulateZeros_expectedReward] at hs
    apply (le_div_iff₀ hw0).mpr
    linarith only [hg,hk,hr,hs,congrArg (fun a => a * extraReach P π) he]
  have ht := (le_div_iff₀ hw0).mp
    (horizon_le_rare_comparison P hN zero_le_one hz hcap hzero)
  have hg : 0 ≤ horizonRatio (n+N) - optimalCompetitiveRatio :=
    sub_nonneg.mpr (global_le_horizon (by omega))
  have hb : 1/8 ≤ w*P.expectedMaximum+(1-w) := by
    linarith only [mul_nonneg hw0.le P.expectedMaximum_nonnegative, hw.2]
  unfold normalizedScalarGap scalarGap
  linarith only [mul_le_mul_of_nonneg_left hb hg, ht,
    congrArg (fun a => horizonRatio (n+N) * a) he]

end ProphetSecretary.FixedHorizon
