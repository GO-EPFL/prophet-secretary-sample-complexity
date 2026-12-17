import ProphetSecretary.Statistics.Implementation.FairCallSchedule
import ProphetSecretary.Statistics.CalibratedFairCalls
import ProphetSecretary.Statistics.ScalarPlannerRationalQuery

/-! # Exact public rational query dimensions -/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

def rationalCalibrationWeightBound (m : ℕ) : ℚ := (4 : ℚ)^8*(2*(m : ℚ))^32

lemma rationalCalibrationWeightBound_cast (m : ℕ) :
    (rationalCalibrationWeightBound m : ℝ)=calibrationWeightBound m := by
  simp only [rationalCalibrationWeightBound,calibrationWeightBound,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast]

private lemma gridTolerance_ratCast (n : ℕ) (β h : ℚ) :
    ((plannerGridTolerance n β h : ℚ) : ℝ)=plannerGridTolerance n (β : ℝ) (h : ℝ) := by
  simp only [plannerGridTolerance,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add]

private lemma nativeBitPrecision_exists (n m : ℕ) [NeZero m] (h : ℚ)
    (hh : (h : ℝ)∈Ioo (0 : ℝ) 1) :
    ∃ j : ℕ, (1/4 : ℚ)^j≤plannerGridTolerance n (rationalCalibrationWeightBound m) h := by
  apply (exists_quarter_pow_le_ratCast _).mp
  rw [gridTolerance_ratCast,rationalCalibrationWeightBound_cast]
  exact exists_confidence_level
    (plannerGridTolerance_pos n (zero_lt_one.trans_le (calibrationWeightBound_ge_one (m := m))) hh.1)
    (plannerGridTolerance_lt_one n (calibrationWeightBound_ge_one (m := m)) hh.2.le)

private lemma nativePublicLevel_exists (m : ℕ) [NeZero m] (h : ℚ) (hh : (h : ℝ)∈Ioo (0 : ℝ) 1) :
    ∃ j : ℕ, (1/4 : ℚ)^j≤scalarPlannerPrecisionRatio (rationalCalibrationWeightBound m) (h/2) := by
  apply (exists_quarter_pow_le_ratCast _).mp
  rw [← scalarPlannerPrecisionRatio_ratCast,rationalCalibrationWeightBound_cast]
  simp only [Rat.cast_div,Rat.cast_ofNat]
  exact scalarPlannerPrecision_exists (calibrationWeightBound_ge_one (m := m))
    ⟨by linarith [hh.1],by linarith [hh.2]⟩

private lemma nativeConfidence_exists (p : ℚ) (hp : (p : ℝ)∈Ioo (0 : ℝ) 1) :
    ∃ j : ℕ, (1/4 : ℚ)^j≤p :=
  (exists_quarter_pow_le_ratCast p).mp (exists_confidence_level hp.1 hp.2)

def nativePublicFairSchedule (n m : ℕ) [NeZero m] (h p : ℚ)
    (hh : (h : ℝ)∈Ioo (0 : ℝ) 1) (hp : (p : ℝ)∈Ioo (0 : ℝ) 1) : FairCallSchedule :=
  ⟨(countedPlannerBitPrecision n (rationalCalibrationWeightBound m) h
    (nativeBitPrecision_exists n m h hh)).1,
   (countedScalarPlannerLevel (rationalCalibrationWeightBound m) (h/2)
    (nativePublicLevel_exists m h hh)).1,
   h,p,nativeConfidence_exists p hp⟩

lemma nativePublicFairSchedule_bits (n m : ℕ) [NeZero m] (h p : ℚ)
    (hh : (h : ℝ)∈Ioo (0 : ℝ) 1) (hp : (p : ℝ)∈Ioo (0 : ℝ) 1) :
    (nativePublicFairSchedule n m h p hh hp).bits=calibrationFairPrecision n m (h : ℝ) hh := by
  let δ := plannerGridTolerance n (rationalCalibrationWeightBound m) h
  have hδ : (δ : ℝ)=plannerGridTolerance n (calibrationWeightBound m) (h : ℝ) := by
    unfold δ
    rw [gridTolerance_ratCast,rationalCalibrationWeightBound_cast]
  let Hr := (exists_quarter_pow_le_ratCast δ).mpr (nativeBitPrecision_exists n m h hh)
  have e := congrArg Prod.fst (countedConfidenceLevel_ratCast δ (nativeBitPrecision_exists n m h hh) Hr)
  have er (u : ℝ) (Hu : ∃ j : ℕ, (1/4 : ℝ)^j≤u) (hu : u=(δ : ℝ)) :
      (countedConfidenceLevel u Hu).1=(countedConfidenceLevel δ (nativeBitPrecision_exists n m h hh)).1 := by
    subst u
    exact e
  unfold nativePublicFairSchedule calibrationFairPrecision countedPlannerBitPrecision
  dsimp only
  rw [er _ _ hδ.symm]

lemma nativePublicFairSchedule_level (n m : ℕ) [NeZero m] (h p : ℚ)
    (hh : (h : ℝ)∈Ioo (0 : ℝ) 1) (hp : (p : ℝ)∈Ioo (0 : ℝ) 1) :
    (nativePublicFairSchedule n m h p hh hp).level=calibrationPlannerLevel m ((h : ℝ)/2) := by
  let Hq := nativePublicLevel_exists m h hh
  have h₁ : (h : ℝ)/2∈Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1],by linarith [hh.2]⟩
  let H := scalarPlannerPrecision_exists (calibrationWeightBound_ge_one (m := m)) h₁
  have Hr : ∃ j : ℕ, (1/4 : ℝ)^j≤scalarPlannerPrecisionRatio
      (rationalCalibrationWeightBound m : ℝ) ((h/2 : ℚ) : ℝ) := by
    simpa only [rationalCalibrationWeightBound_cast,Rat.cast_div,Rat.cast_ofNat] using H
  have hL := countedScalarPlannerLevel_ratCast (rationalCalibrationWeightBound m) (h/2) Hq Hr
  unfold nativePublicFairSchedule calibrationPlannerLevel scalarPlannerLevel
  dsimp only
  rw [dif_pos H]
  simpa only [rationalCalibrationWeightBound_cast,Rat.cast_div,Rat.cast_ofNat] using hL.symm


end ProphetSecretary.Statistics.Calibration
