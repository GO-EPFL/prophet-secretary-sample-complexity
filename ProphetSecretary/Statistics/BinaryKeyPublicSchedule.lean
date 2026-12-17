import ProphetSecretary.Statistics.CalibratedKeyFairSchedule
import ProphetSecretary.Statistics.BinaryFairStartup

/-! # Executed startup for the public independent-key query schedule -/

open Set

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m : ℕ} [NeZero m]

lemma nativeKeyPublicFairSchedule_spec (h p : ℚ)
    (hh : (h:ℝ)∈Ioo (0:ℝ) 1) (hp : (p:ℝ)∈Ioo (0:ℝ) 1) :
    let s := nativePublicFairSchedule ((n+1)^2) m h p hh hp
    s.bits=keyPublicFairPrecision n m (h:ℝ) hh ∧ s.level=keyPublicFairLevel m (h:ℝ) ∧
      (calibrationWeightBound m)^2*(1/3:ℝ)^s.level/16≤((h:ℝ)/2)^2/64 ∧
      calibrationWeightBound m*(4+((n:ℝ)+1)^2)/(h:ℝ)≤((2^s.bits:ℕ):ℝ) := by
  dsimp only
  have hb := nativePublicFairSchedule_bits ((n+1)^2) m h p hh hp
  have hr := nativePublicFairSchedule_level ((n+1)^2) m h p hh hp
  refine ⟨hb,hr,?_,?_⟩
  · rw [hr]
    exact keyPublicFairLevel_error (h:ℝ) hh
  · rw [hb]
    exact keyPublicFairPrecision_grid (h:ℝ) hh

lemma countedBinaryKeyStartup_value (beta h p : BinaryRational)
    (hBeta : beta.value=rationalCalibrationWeightBound m)
    (hh : (h.value:ℝ)∈Ioo (0:ℝ) 1) (hp : (p.value:ℝ)∈Ioo (0:ℝ) 1) :
    let q := countedBinaryFairStartup ((n+1)^2) beta h p
    let s := nativePublicFairSchedule ((n+1)^2) m h.value p.value hh hp
    q.level=keyPublicFairLevel m (h.value:ℝ) ∧
      q.precision=keyPublicFairPrecision n m (h.value:ℝ) hh ∧
      q.halfCopies=(countedConfidenceLevel s.failure s.confidence).1 := by
  have hq := countedBinaryFairStartup_value ((n+1)^2) m beta h p hBeta hh hp
  have hs := nativeKeyPublicFairSchedule_spec (n := n) (m := m) h.value p.value hh hp
  exact ⟨hq.1.trans hs.2.1,hq.2.1.trans hs.1,hq.2.2⟩

end ProphetSecretary.Statistics.Calibration
