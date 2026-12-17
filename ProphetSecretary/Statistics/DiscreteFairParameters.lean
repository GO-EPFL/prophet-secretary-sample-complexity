import ProphetSecretary.Statistics.DiscreteKeyParameters
import ProphetSecretary.Statistics.CalibratedKeyFairMargin
import ProphetSecretary.Statistics.DiscreteClockConfidence

/-! # Finite-bit scalar callbacks for discrete calibration -/

open MeasureTheory Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ} [NeZero m]

noncomputable def discreteFairSeedLaw (n m : ℕ) [NeZero m] (h p : ℝ)
    (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :
    Measure (PublicCalibrationKeyFairSeed n m h p hh hp) :=
  calibrationKeyFairSeedLaw n (keyPublicFairPrecision n m h hh) (keyPublicFairLevel m h) p
    (exists_confidence_level hp.1 hp.2)

instance (n m : ℕ) [NeZero m] (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :
    IsProbabilityMeasure (discreteFairSeedLaw n m h p hh hp) := by
  unfold discreteFairSeedLaw
  infer_instance

noncomputable def discreteFairTargetCall (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :
    DiscreteTargetEstimator n m (PublicCalibrationKeyFairSeed n m h p hh hp) :=
  fun q z s => publicCalibrationKeyFairCall h p hh hp q Finset.univ 1 z s

lemma measurable_publicCalibrationKeyFairCall (h p : ℝ)
    (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :
    Measurable (fun q : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PublicCalibrationKeyFairSeed n m h p hh hp))) =>
      publicCalibrationKeyFairCall h p hh hp q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  measurable_calibrationKeyFairCall _ _ _ _

lemma measurable_discreteFairTargetCall (h p : ℝ)
    (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :
    Measurable (fun q : Reservoir n m × (ℝ × PublicCalibrationKeyFairSeed n m h p hh hp) =>
      discreteFairTargetCall h p hh hp q.1 q.2.1 q.2.2) :=
  measurable_calibrationKeyFairTargetCall _ _ _ _

lemma discreteFairTargetCall_correct (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (q : Reservoir n m) (hq : ∀ i l,q i l∈Icc (0:ℝ) 1)
    (hc : (totalEmpiricalInstance q).positiveCount≤targetCountCutoff m) {z : ℝ} (hz : z∈Icc (0:ℝ) 4) :
    (discreteFairSeedLaw n m h p hh hp).real {s | h < |discreteFairTargetCall h p hh hp q z s-
      optimalScalarValue (totalEmpiricalInstance q) 1 z|}≤p := by
  simpa only [discreteFairSeedLaw,discreteFairTargetCall,empirical_initial_continuation_eq q hz.1] using
    publicCalibrationKeyFairCall_correct h p hh hp q hq hc Finset.univ 1 z ⟨zero_le_one,le_rfl⟩ hz

lemma discreteFairClockCall_correct (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (f : ℝ → ℝ) {δ : ℝ} (hδ : 0≤δ) (hm : 2≤m)
    (hf : ∀ t∈Icc (0:ℝ) 1,f t∈Icc (0:ℝ) t ∧ t-f t≤δ) (hMesh : δ≤h/(m:ℝ))
    (q : Reservoir n m) (hq : ∀ i l,q i l∈Icc (0:ℝ) 1)
    (hc : (totalEmpiricalInstance q).positiveCount≤targetCountCutoff m)
    (A : Finset (Fin n)) {u z : ℝ} (hu : u∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 4) :
    (discreteFairSeedLaw n m h p hh hp).real {s | h < |discreteClockEstimate f
      (publicCalibrationKeyFairCall h p hh hp) q A u z s-
      (totalEmpiricalInstance q).continuationValue A u 1 z|}≤p :=
  discreteClockEstimate_confidence _ f hδ hh.1 hm hf hMesh _ q A hu hz
    (fun v hv => publicCalibrationKeyFairCall_margin h p hh hp q hq hc A v z hv hz)

end ProphetSecretary.Statistics.Calibration
