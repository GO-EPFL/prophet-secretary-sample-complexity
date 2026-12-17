import ProphetSecretary.Statistics.CalibratedKeyFairSchedule
import ProphetSecretary.Statistics.ScalarKeyConfidenceMargin

/-! # Accuracy margin of public finite-bit policy callbacks -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m : ℕ} [NeZero m]

lemma calibrationKeyFairCall_margin (R b : ℕ) (h p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (hR : (calibrationWeightBound m)^2*(1/3:ℝ)^R/16≤(h/2)^2/64)
    (hGrid : calibrationWeightBound m*(4+((n:ℝ)+1)^2)/h≤((2^b:ℕ):ℝ))
    (y : Reservoir n m) (hy : ∀ i j,y i j∈Icc (0:ℝ) 1)
    (hc : (totalEmpiricalInstance y).positiveCount≤targetCountCutoff m)
    (A : Finset (Fin n)) (u z : ℝ) (hu : u∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 4) :
    (calibrationKeyFairSeedLaw n b R p H).real {s | 5*h/6 < |calibrationKeyFairCall R b p H y A u z s-
      (totalEmpiricalInstance y).continuationValue A u 1 z|}≤p := by
  have hβ := scalarPlannerWeight_le_calibrationBound y (fun i j => (hy i j).1) hc A
  have hβ0 := scalarPlannerWeight_pos y A
  have hPrec : (scalarPlannerWeight y A)^2*(1/3:ℝ)^R/16≤(h/2)^2/64 := by
    apply le_trans _ hR
    gcongr
  have hG : scalarPlannerWeight y A*(4+((n:ℝ)+1)^2)/h≤((2^b:ℕ):ℝ) := by
    apply le_trans _ hGrid
    gcongr
    exact hh.1.le
  have hQ := scalarKeyFairQuery_margin y (fun i j => (hy i j).1) (fun i j => (hy i j).2)
    b (A,(u,z)) R h p hh.1 hp.1 hp.2 H hPrec hG
  have he : scalarPlannerValue y (fun i j => (hy i j).1) (A,(u,z))=
      (totalEmpiricalInstance y).continuationValue A u 1 z := by
    rw [scalarPlannerValue_eq_continuation y _ A hu hz,planner_empirical_eq]
  simpa only [calibrationKeyFairSeedLaw,calibrationKeyFairCall,scalarPlannerClampRows_eq y hy,he] using hQ

lemma publicCalibrationKeyFairCall_margin (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (y : Reservoir n m) (hy : ∀ i j,y i j∈Icc (0:ℝ) 1)
    (hc : (totalEmpiricalInstance y).positiveCount≤targetCountCutoff m)
    (A : Finset (Fin n)) (u z : ℝ) (hu : u∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 4) :
    (calibrationKeyFairSeedLaw n (keyPublicFairPrecision n m h hh) (keyPublicFairLevel m h) p
      (exists_confidence_level hp.1 hp.2)).real {s | 5*h/6 < |publicCalibrationKeyFairCall h p hh hp y A u z s-
        (totalEmpiricalInstance y).continuationValue A u 1 z|}≤p :=
  calibrationKeyFairCall_margin _ _ h p _ hh hp (keyPublicFairLevel_error h hh)
    (keyPublicFairPrecision_grid h hh) y hy hc A u z hu hz

end ProphetSecretary.Statistics.Calibration
