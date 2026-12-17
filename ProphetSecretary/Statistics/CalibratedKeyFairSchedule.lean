import ProphetSecretary.Statistics.CalibratedKeyFairCalls
import ProphetSecretary.Statistics.CalibratedFairCalls

/-! # Uniform public precision for bounded independent-key planning -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Model ProphetSecretary.Probability

variable {n m : ℕ} [NeZero m]

lemma third_rate_le_half_rate (β : ℝ) (r : ℕ) :
    β^2*(1/3:ℝ)^r/16≤25*β^2*(1/2:ℝ)^r := by
  have hPow : (1/3:ℝ)^r≤(1/2:ℝ)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have h := mul_le_mul_of_nonneg_left hPow (sq_nonneg β)
  have h0 : 0≤β^2*(1/2:ℝ)^r := by positivity
  nlinarith only [h,h0]

noncomputable def keyPublicFairLevel (m : ℕ) (h : ℝ) : ℕ := calibrationPlannerLevel m (h/2)

noncomputable def keyPublicFairPrecision (n m : ℕ) [NeZero m] (h : ℝ) (hh : h∈Ioo (0:ℝ) 1) : ℕ :=
  calibrationFairPrecision ((n+1)^2) m h hh

lemma keyPublicFairLevel_error (h : ℝ) (hh : h∈Ioo (0:ℝ) 1) :
    (calibrationWeightBound m)^2*(1/3:ℝ)^keyPublicFairLevel m h/16≤(h/2)^2/64 := by
  have hHalf : h/2∈Ioo (0:ℝ) 1 := ⟨by linarith [hh.1],by linarith [hh.2]⟩
  exact (third_rate_le_half_rate _ _).trans (calibrationPlannerLevel_error
    (zero_le_one.trans (calibrationWeightBound_ge_one (m := m))) le_rfl hHalf)

lemma keyPublicFairPrecision_grid (h : ℝ) (hh : h∈Ioo (0:ℝ) 1) :
    calibrationWeightBound m*(4+((n:ℝ)+1)^2)/h≤((2^keyPublicFairPrecision n m h hh:ℕ):ℝ) := by
  let β := calibrationWeightBound m
  let N : ℝ := ((2^keyPublicFairPrecision n m h hh:ℕ):ℝ)
  have hN : 0<N := by dsimp only [N]; positivity
  have hβ : 0≤β := zero_le_one.trans (calibrationWeightBound_ge_one (m := m))
  have hE := calibrationFairPrecision_error (n := (n+1)^2) h hh (β := β) le_rfl
  have hE' : β*(10*(((n+1)^2:ℕ):ℝ)+4)/(3*N)≤h/4 := by
    simpa only [N,keyPublicFairPrecision,mul_div_assoc] using hE
  have hP := (div_le_iff₀ (by positivity : (0:ℝ)<3*N)).1 hE'
  have hCast : (((n+1)^2:ℕ):ℝ)=((n:ℝ)+1)^2 := by push_cast; rfl
  rw [hCast] at hP
  have hC : 3*(4+((n:ℝ)+1)^2)≤4*(10*((n:ℝ)+1)^2+4) := by
    nlinarith only [sq_nonneg ((n:ℝ)+1)]
  have hScale := mul_le_mul_of_nonneg_left hC hβ
  apply (div_le_iff₀ hh.1).2
  change β*(4+((n:ℝ)+1)^2)≤N*h
  nlinarith only [hP,hScale]

abbrev PublicCalibrationKeyFairSeed (n m : ℕ) [NeZero m] (h p : ℝ)
    (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :=
  CalibrationKeyFairSeed n (keyPublicFairPrecision n m h hh) (keyPublicFairLevel m h) p
    (exists_confidence_level hp.1 hp.2)

noncomputable def publicCalibrationKeyFairCall (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :
    ContinuationEstimator n m (PublicCalibrationKeyFairSeed n m h p hh hp) :=
  calibrationKeyFairCall (keyPublicFairLevel m h) (keyPublicFairPrecision n m h hh) p
    (exists_confidence_level hp.1 hp.2)

lemma publicCalibrationKeyFairCall_correct (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (y : Reservoir n m) (hy : ∀ i j,y i j∈Icc (0:ℝ) 1)
    (hc : (totalEmpiricalInstance y).positiveCount≤targetCountCutoff m)
    (A : Finset (Fin n)) (u z : ℝ) (hu : u∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 4) :
    (calibrationKeyFairSeedLaw n (keyPublicFairPrecision n m h hh) (keyPublicFairLevel m h) p
      (exists_confidence_level hp.1 hp.2)).real {s | h < |publicCalibrationKeyFairCall h p hh hp y A u z s-
        (totalEmpiricalInstance y).continuationValue A u 1 z|}≤p :=
  calibrationKeyFairCall_correct _ _ h p _ hh hp (keyPublicFairLevel_error h hh)
    (keyPublicFairPrecision_grid h hh) y hy hc A u z hu hz

end ProphetSecretary.Statistics.Calibration
