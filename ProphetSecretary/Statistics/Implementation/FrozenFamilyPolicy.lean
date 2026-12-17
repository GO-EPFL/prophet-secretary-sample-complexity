import ProphetSecretary.Statistics.CalibratedPolicyFamily

/-! # A numerical policy family with its empirical input fixed -/

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} {PSeed : Type} [MeasurableSpace PSeed] [NeZero m]

noncomputable def frozenFamilyPolicy (zlo zhi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (j : Fin (J+1)) : Policy (PolicyQueryArray n J PSeed) n where
  decide r t i x H := (numericalFamilyPolicy zlo zhi estimate j).decide (q,r) t i x H


end ProphetSecretary.Statistics.Calibration
