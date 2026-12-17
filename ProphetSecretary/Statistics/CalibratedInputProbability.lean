import ProphetSecretary.Statistics.CalibratedInputMoments

/-!
# Probability of replacing the empirical design by zero

The complete independent first block has positive-count variance at
most `L(P)/m`. Chebyshev gives the explicit cutoff probability used in
`eq:calibration-count-probability`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m : ℕ} [NeZero m]

omit [NeZero m] in
lemma calibratedCountCutoff_ge_four_log (hm : 1≤m) :
    4*Real.log (m:ℝ)≤calibratedCountCutoff m :=
  mul_le_mul_of_nonneg_left (log_le_clog_two m hm) (by norm_num)

omit [NeZero m] in
lemma half_le_log_of_two_le (hm : 2≤m) : (1/2:ℝ)≤Real.log (m:ℝ) := by
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have hInv : (m:ℝ)⁻¹≤(1/2:ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hmR
  linarith [Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ)<m)]

/-- The exact count cutoff has failure probability at most `1/(2m log m)`. -/
theorem calibratedInput_cutoff_probability (P : Instance n) (hm : 2≤m)
    (hCount : P.positiveCount≤2*Real.log (m:ℝ)) :
    (P.trainingCoordinateLaw m).real {y | calibratedCountCutoff m<empiricalPositiveCount y}≤
      1/(2*(m:ℝ)*Real.log (m:ℝ)) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hm)
  have hl : (0:ℝ)<Real.log (m:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (half_le_log_of_two_le hm)
  have hcut := calibratedCountCutoff_ge_four_log (le_trans (by norm_num : 1≤2) hm)
  have hg : 2*Real.log (m:ℝ)≤calibratedCountCutoff m-P.positiveCount := by linarith
  have hg0 : 0<calibratedCountCutoff m-P.positiveCount := (mul_pos (by norm_num) hl).trans_le hg
  obtain ⟨hLp,hMean,hVar⟩ := empiricalPositiveCount_moments (m:=m) P
  have ht := meas_ge_le_variance_div_sq hLp hg0
  rw [hMean] at ht
  have hsub : {y : (Fin n × Fin m) → ℝ | calibratedCountCutoff m<empiricalPositiveCount y}⊆
      {y | calibratedCountCutoff m-P.positiveCount≤|empiricalPositiveCount y-P.positiveCount|} := by
    intro y hy
    change calibratedCountCutoff m<empiricalPositiveCount y at hy
    exact (sub_le_sub_right hy.le _).trans (le_abs_self _)
  have htR := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ((measure_mono hsub).trans ht)
  calc
    _ ≤ variance (@empiricalPositiveCount n m) (P.trainingCoordinateLaw m)/(calibratedCountCutoff m-P.positiveCount)^2 := htR
    _ ≤ (P.positiveCount/(m:ℝ))/(calibratedCountCutoff m-P.positiveCount)^2 :=
      div_le_div_of_nonneg_right hVar (sq_nonneg _)
    _ = P.positiveCount/((m:ℝ)*(calibratedCountCutoff m-P.positiveCount)^2) := by rw [div_div]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos hmR (sq_pos_of_pos hg0)) (mul_pos (mul_pos (by norm_num) hmR) hl)).mpr
      have hSq : (2*Real.log (m:ℝ))^2≤(calibratedCountCutoff m-P.positiveCount)^2 :=
        pow_le_pow_left₀ (by positivity) hg 2
      have hNum := mul_le_mul_of_nonneg_right hCount (show 0≤2*Real.log (m:ℝ) by positivity)
      have hBase : P.positiveCount*(2*Real.log (m:ℝ))≤(calibratedCountCutoff m-P.positiveCount)^2 := by nlinarith
      have hMul := mul_le_mul_of_nonneg_left hBase hmR.le
      nlinarith only [hMul]

theorem calibratedInput_cutoff_probability_le_inverse (P : Instance n) (hm : 2≤m)
    (hCount : P.positiveCount≤2*Real.log (m:ℝ)) :
    (P.trainingCoordinateLaw m).real {y | calibratedCountCutoff m<empiricalPositiveCount y}≤1/(m:ℝ) := by
  apply (calibratedInput_cutoff_probability P hm hCount).trans
  apply one_div_le_one_div_of_le (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hm))
  nlinarith [half_le_log_of_two_le hm,(show (0:ℝ)≤m by positivity)]

end ProphetSecretary.Statistics.Calibration
