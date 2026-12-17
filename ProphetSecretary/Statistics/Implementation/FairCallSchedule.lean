import ProphetSecretary.Probability.ConfidenceLevel

/-! # Public scalar-query dimensions and tolerances -/

namespace ProphetSecretary.Statistics.Calibration

structure FairCallSchedule where
  bits : ℕ
  level : ℕ
  accuracy : ℚ
  failure : ℚ
  confidence : ∃ j : ℕ, (1/4 : ℚ)^j ≤ failure


end ProphetSecretary.Statistics.Calibration
