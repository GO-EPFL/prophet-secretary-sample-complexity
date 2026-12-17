import ProphetSecretary.Statistics.CalibrationRankDecode
import ProphetSecretary.Statistics.PlannerPrimitiveHeight

/-! # Rational heights of decoded dyadic clocks -/

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability

lemma countedRationalRankClocks_height {n : ℕ} (b : ℕ) (bits : RankCalibrationClockBits n b) (i : Fin n) :
    RationalHeight ((countedRationalRankClocks b bits).1.get i) b := by
  rw [show (countedRationalRankClocks b bits).1.get i = (countedDyadicSortedClocks b bits).1 i from
    congrFun (countedRationalRankClocks_value b bits) i]
  exact gridPoint_height b _

lemma countedStoredDyadicUniform_height (b : ℕ) (bits : Fin b → Bool) :
    RationalHeight (countedStoredDyadicUniform b bits).1 b := by
  rw [countedStoredDyadicUniform_value]
  exact gridPoint_height b _


end ProphetSecretary.Statistics.Calibration
