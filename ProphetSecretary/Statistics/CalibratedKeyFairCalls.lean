import ProphetSecretary.Statistics.CalibratedKeyCalls
import ProphetSecretary.Statistics.ScalarKeyFairQuery

/-! # Public-depth fair-bit continuation callbacks -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m : ℕ}

abbrev CalibrationKeyFairSeed (n b R : ℕ) (p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) :=
  Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeyFairSeed n b) R

noncomputable def calibrationKeyFairSeedLaw (n b R : ℕ) (p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) :
    Measure (CalibrationKeyFairSeed n b R p H) :=
  Measure.pi fun _ => sixSampleTreeLaw (independentKeyFairSeedLaw n b) R

instance (n b R : ℕ) (p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) :
    IsProbabilityMeasure (calibrationKeyFairSeedLaw n b R p H) := by
  unfold calibrationKeyFairSeedLaw
  infer_instance

noncomputable def calibrationKeyFairCall (R b : ℕ) (p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) :
    ContinuationEstimator n m (CalibrationKeyFairSeed n b R p H) :=
  fun y A u z seed => (scalarKeyFairQuery (scalarPlannerClampRows y) b (A,(u,z)) R p H seed).value

lemma measurable_calibrationKeyFairCall (R b : ℕ) (p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) :
    Measurable (fun q : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × CalibrationKeyFairSeed n b R p H))) =>
      calibrationKeyFairCall R b p H q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let Ω := Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × CalibrationKeyFairSeed n b R p H)))
  let X := ScalarKeyMedianInput n (fun _ => m) R (confidenceCopyCount p H)
  have ht := measurePreserving_sixSampleTreeMap (measurePreserving_independentKeyFairSeedReal n b) R
  have hp := measurePreserving_pi
    (fun _ : Fin (confidenceCopyCount p H) => sixSampleTreeLaw (independentKeyFairSeedLaw n b) R)
    (fun _ => sixSampleTreeLaw (independentKeyRoundedSeedLaw n (2^b) (by positivity)) R) (fun _ => ht)
  let g : Ω → X := fun q => ((q.1,(q.2.1,(q.2.2.1,q.2.2.2.1))),
    fun i => sixSampleTreeMap (independentKeyFairSeedReal b) R (q.2.2.2.2 i))
  have hdata : Measurable (fun q : Ω => (q.1,(q.2.1,(q.2.2.1,q.2.2.2.1)))) := by fun_prop
  have hseed : Measurable (fun q : Ω => q.2.2.2.2) := by fun_prop
  have hg : Measurable g := hdata.prodMk (hp.measurable.comp hseed)
  let f : X → ℝ := fun q => (scalarKeyQueryAtLevel (scalarPlannerClampRows q.1.1) q.1.2 R p H q.2).value
  change Measurable (f ∘ g)
  have hf : Measurable f := measurable_scalarKeyQueryAtLevel_clamped_data R p H
  exact hf.comp hg

variable [NeZero m]

lemma calibrationKeyFairCall_correct (R b : ℕ) (h p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (hR : (calibrationWeightBound m)^2*(1/3:ℝ)^R/16≤(h/2)^2/64)
    (hGrid : calibrationWeightBound m*(4+((n:ℝ)+1)^2)/h≤((2^b:ℕ):ℝ))
    (y : Reservoir n m) (hy : ∀ i j,y i j∈Icc (0:ℝ) 1)
    (hc : (totalEmpiricalInstance y).positiveCount≤targetCountCutoff m)
    (A : Finset (Fin n)) (u z : ℝ) (hu : u∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 4) :
    (calibrationKeyFairSeedLaw n b R p H).real {s | h < |calibrationKeyFairCall R b p H y A u z s-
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
  have hQ := scalarKeyFairQuery_correct y (fun i j => (hy i j).1) (fun i j => (hy i j).2)
    b (A,(u,z)) R h p hh.1 hp.1 hp.2 H hPrec hG
  have he : scalarPlannerValue y (fun i j => (hy i j).1) (A,(u,z))=
      (totalEmpiricalInstance y).continuationValue A u 1 z := by
    rw [scalarPlannerValue_eq_continuation y _ A hu hz,planner_empirical_eq]
  simpa only [calibrationKeyFairSeedLaw,calibrationKeyFairCall,scalarPlannerClampRows_eq y hy,he] using hQ.2.1

noncomputable def calibrationKeyFairTargetCall (R b : ℕ) (p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) :
    TargetEstimator n m (CalibrationKeyFairSeed n b R p H) :=
  fun y z s => calibrationKeyFairCall R b p H y Finset.univ 1 z s

omit [NeZero m] in
lemma measurable_calibrationKeyFairTargetCall (R b : ℕ) (p : ℝ) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) :
    Measurable (fun q : Reservoir n m × (ℝ × CalibrationKeyFairSeed n b R p H) =>
      calibrationKeyFairTargetCall R b p H q.1 q.2.1 q.2.2) := by
  let f := fun q : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × CalibrationKeyFairSeed n b R p H))) =>
    calibrationKeyFairCall R b p H q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  let g : Reservoir n m × (ℝ × CalibrationKeyFairSeed n b R p H) →
      Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × CalibrationKeyFairSeed n b R p H))) :=
    fun q => (q.1,(Finset.univ,(1,q.2)))
  change Measurable (f ∘ g)
  exact (measurable_calibrationKeyFairCall R b p H).comp (by fun_prop : Measurable g)

end ProphetSecretary.Statistics.Calibration
