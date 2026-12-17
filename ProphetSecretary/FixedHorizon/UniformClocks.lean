import ProphetSecretary.FixedHorizon.ClockCost
import ProphetSecretary.FixedHorizon.JackpotEstimate
import ProphetSecretary.Model.ContinuationSlope

/-! # One clock bound for the whole compressed family -/

open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

theorem uniform_clock_control {S : ℝ} (hS : 0 ≤ S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N : ℕ), 0 < N → n ≤ N →
      ∀ (P : Instance n), (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) → P.totalFirstMoment ≤ S →
      ∀ w ∈ Icc (1/8:ℝ) (7/8), ClockControl P N w K := by
  let d : ℝ := 1/1024
  let ρ : ℝ := 1/32
  have hd : 0 < d := by norm_num [d]
  have hr : 0 < ρ := by norm_num [ρ]
  refine ⟨40*Real.pi/(ρ*(1/7)) * (2*S/(1/7)+1)^2 + 8*Real.pi/d^5, by positivity, ?_⟩
  intro n N hN hn P hcap hs w hw
  have hP := P.integrable_maximum_of_bounded hcap
  let z := (1-w)/w
  have hw0 : 0 < w := by linarith only [hw.1]
  have hz : 1/7 ≤ z := (le_div_iff₀ hw0).mpr (by linarith only [hw.2])
  have hz0 : 0 < z := by linarith
  have hdz : 4*d ≤ ρ*z := by dsimp [d,ρ]; linarith only [hz]
  apply clockControl_of_unnormalized P hP hw
  intro π
  have h := simulatedClockError_le P hP π hN hn hz0 hr hd (by norm_num [d]) hdz
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ 40*Real.pi by positivity)
    (show 0 < ρ*(1/7) by positivity) (mul_le_mul_of_nonneg_left hz hr.le)
  have h2 := div_le_div₀ (show 0 ≤ 2*S by positivity) (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) < 1/7) hz
  have hv : 0 ≤ 2*P.totalFirstMoment/z+1 :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) P.totalFirstMoment_nonnegative) hz0.le)
      zero_le_one
  have h3 := pow_le_pow_left₀ hv (add_le_add_left h2 1) 2
  refine h.trans (add_le_add ?_ (div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul h1 h3 (sq_nonneg _) (by positivity)) _) (Nat.cast_nonneg N)))
  unfold ρ z
  exact le_of_eq (by ring)

end ProphetSecretary.FixedHorizon
