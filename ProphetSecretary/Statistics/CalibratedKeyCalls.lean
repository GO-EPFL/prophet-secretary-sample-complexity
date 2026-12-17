import ProphetSecretary.Statistics.ScalarKeySeedBank
import ProphetSecretary.Statistics.CalibratedScalarCalls

/-! # Independent-key scalar callbacks for calibration -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n m : ℕ} [NeZero m]

noncomputable def calibrationKeyPlannerLevel (m : ℕ) (h : ℝ) : ℕ :=
  scalarKeyLevel (calibrationWeightBound m) h

lemma calibrationKeyPlannerLevel_error {β h : ℝ} (hβ : 0 ≤ β) (hb : β ≤ calibrationWeightBound m)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    β^2*(1/3 : ℝ)^calibrationKeyPlannerLevel m h/16 ≤ h^2/64 := by
  apply le_trans _ (scalarKeyLevel_error (calibrationWeightBound_ge_one (m := m)) hh)
  unfold calibrationKeyPlannerLevel
  gcongr

abbrev CalibrationKeyPlannerSeed (n m : ℕ) (h p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :=
  ScalarKeySeedBank n (calibrationKeyPlannerLevel m h)
    (confidenceCopyCount p (exists_confidence_level hp.1 hp.2))

noncomputable def calibrationKeyPlannerSeedLaw (n m : ℕ) (h p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Measure (CalibrationKeyPlannerSeed n m h p hp) :=
  scalarKeySeedBankLaw _ _ _

instance (n m : ℕ) (h p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (calibrationKeyPlannerSeedLaw n m h p hp) := by
  unfold calibrationKeyPlannerSeedLaw
  infer_instance

noncomputable def calibrationKeyPlannerCall (h p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuationEstimator n m (CalibrationKeyPlannerSeed n m h p hp) :=
  fun y A u z s => scalarKeyBankQuery (calibrationKeyPlannerLevel m h) h p
    (exists_confidence_level hp.1 hp.2) y (A,(u,z)) s

omit [NeZero m] in
set_option maxHeartbeats 800000 in
theorem measurable_calibrationKeyPlannerCall (h p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Measurable (fun q : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × CalibrationKeyPlannerSeed n m h p hp))) =>
      calibrationKeyPlannerCall h p hp q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let Ω := Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × CalibrationKeyPlannerSeed n m h p hp)))
  have hA : Measurable (fun q : Ω => q.2.1) := measurable_fst.comp measurable_snd
  have hu : Measurable (fun q : Ω => q.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hz : Measurable (fun q : Ω => q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hs : Measurable (fun q : Ω => q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hin : Measurable (fun q : Ω => ((q.1,(q.2.1,(q.2.2.1,q.2.2.2.1))),q.2.2.2.2)) :=
    (measurable_fst.prodMk (hA.prodMk (hu.prodMk hz))).prodMk hs
  let X := ScalarPlannerDataState n (fun _ => m) × CalibrationKeyPlannerSeed n m h p hp
  let f : X → ℝ := fun q => scalarKeyBankQuery (calibrationKeyPlannerLevel m h) h p
    (exists_confidence_level hp.1 hp.2) q.1.1 q.1.2 q.2
  let g : Ω → X := fun q => ((q.1,(q.2.1,(q.2.2.1,q.2.2.2.1))),q.2.2.2.2)
  change Measurable (f ∘ g)
  have hf : Measurable f := measurable_scalarKeyBankQuery (n := n) (k := fun _ => m)
    (calibrationKeyPlannerLevel m h) h p (exists_confidence_level hp.1 hp.2)
  have hg : Measurable g := hin
  exact hf.comp hg

theorem calibrationKeyPlannerCall_correct (h p : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) (y : Reservoir n m) (hy : ∀ i j, y i j ∈ Icc (0 : ℝ) 1)
    (hc : (totalEmpiricalInstance y).positiveCount ≤ targetCountCutoff m)
    (A : Finset (Fin n)) (u z : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 4) :
    (calibrationKeyPlannerSeedLaw n m h p hp).real {s | h < |calibrationKeyPlannerCall h p hp y A u z s -
      (totalEmpiricalInstance y).continuationValue A u 1 z|} ≤ p := by
  have hβ := scalarPlannerWeight_ge_one (k := fun _ => m) y A
  have hB := scalarPlannerWeight_le_calibrationBound y (fun i j => (hy i j).1) hc A
  have hR := calibrationKeyPlannerLevel_error (zero_le_one.trans hβ) hB hh
  have hQuery := scalarKeyBankQuery_correct (calibrationKeyPlannerLevel m h) h p
    (exists_confidence_level hp.1 hp.2) hh hp y hy (A,(u,z)) hR
  rwa [scalarPlannerValue_eq_continuation y _ A hu hz, planner_empirical_eq] at hQuery

noncomputable def calibrationKeyTargetCall (h p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    TargetEstimator n m (CalibrationKeyPlannerSeed n m h p hp) :=
  fun y z s => calibrationKeyPlannerCall h p hp y Finset.univ 1 z s

omit [NeZero m] in
theorem measurable_calibrationKeyTargetCall (h p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Measurable (fun q : Reservoir n m × (ℝ × CalibrationKeyPlannerSeed n m h p hp) =>
      calibrationKeyTargetCall h p hp q.1 q.2.1 q.2.2) := by
  let Ω := Reservoir n m × (ℝ × CalibrationKeyPlannerSeed n m h p hp)
  let X := Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × CalibrationKeyPlannerSeed n m h p hp)))
  let f : X → ℝ := fun q => calibrationKeyPlannerCall h p hp q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  let g : Ω → X := fun q => (q.1,(Finset.univ,(1,q.2)))
  change Measurable (f ∘ g)
  have hf : Measurable f := measurable_calibrationKeyPlannerCall (n := n) (m := m) h p hp
  have h₀ : Measurable (fun q : Ω => q.1) := measurable_fst
  have h₁ : Measurable (fun q : Ω => q.2) := measurable_snd
  have hg : Measurable g := h₀.prodMk (measurable_const.prodMk (measurable_const.prodMk h₁))
  exact hf.comp hg

end ProphetSecretary.Statistics.Calibration
