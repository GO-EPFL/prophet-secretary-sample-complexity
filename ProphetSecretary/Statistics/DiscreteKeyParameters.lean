import ProphetSecretary.Statistics.DiscreteBoundedGuarantee
import ProphetSecretary.Statistics.CalibratedKeyCalls

/-! # Public tolerances and confidence budgets for the discrete key learner -/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

noncomputable def discreteTargetFailureBudget (m J : ℕ) : ℝ :=1/((m:ℝ)^2*(J+1))

lemma discreteTargetFailureBudget_mem (m J : ℕ) (hm : 0<m) (hJ : 0<J) :
    discreteTargetFailureBudget m J∈Ioo (0:ℝ) 1 := by
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hJ1 : (1:ℝ)≤J := by exact_mod_cast hJ
  have hMSq : (1:ℝ)≤(m:ℝ)^2 := one_le_pow₀ hm1
  have hDen : (1:ℝ)<(m:ℝ)^2*((J:ℝ)+1) := by
    have h := mul_le_mul_of_nonneg_right hMSq (by positivity : 0≤(J:ℝ)+1)
    nlinarith only [h,hJ1]
  exact ⟨div_pos (by norm_num) (by linarith only [hDen]),(div_lt_one (by linarith only [hDen])).mpr hDen⟩

lemma discretePolicyFailureBudget_mem (n m J : ℕ) (hn : 0<n) (hm : 0<m) (hJ : 0<J) :
    discretePolicyFailureBound n m J∈Ioo (0:ℝ) 1 := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hJ1 : (1:ℝ)≤J := by exact_mod_cast hJ
  have hMN : (1:ℝ)≤(m:ℝ)^2*(n:ℝ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hn1
  have hDen : (1:ℝ)<(m:ℝ)^2*(n:ℝ)*((J:ℝ)+1) := by
    have h := mul_le_mul_of_nonneg_right hMN (by positivity : 0≤(J:ℝ)+1)
    nlinarith only [h,hJ1]
  exact ⟨div_pos (by norm_num) (by linarith only [hDen]),(div_lt_one (by linarith only [hDen])).mpr hDen⟩

lemma discretePolicyAccuracy_mem (m : ℕ) (hm : 0<m) {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4) :
    discretePolicyAccuracy m lo∈Ioo (0:ℝ) 1 := by
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hC : (0:ℝ)≤calibratedCountCutoff m := by unfold calibratedCountCutoff; positivity
  have hS : (1:ℝ)≤(1+calibratedCountCutoff m)^2 := one_le_pow₀ (by linarith only [hC])
  have hDen : (1:ℝ)≤(m:ℝ)*(1+calibratedCountCutoff m)^2 := one_le_mul_of_one_le_of_one_le hm1 hS
  refine ⟨div_pos hlo (by linarith only [hDen]),?_⟩
  have h := div_le_self hlo.le hDen
  exact h.trans_lt (by linarith only [hlh])

lemma inverseSampleAccuracy_mem (m : ℕ) (hm : 2≤m) : 1/(m:ℝ)∈Ioo (0:ℝ) 1 := by
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  exact ⟨div_pos (by norm_num) (by linarith only [hmR]),(div_lt_one (by linarith only [hmR])).mpr (by linarith only [hmR])⟩

lemma calibratedReservoir_unit {n m : ℕ} (q : Reservoir n m) (hq : ∀ i l,q i l∈Icc (0:ℝ) 1) :
    ∀ i l,calibratedReservoir q i l∈Icc (0:ℝ) 1 := by
  unfold calibratedReservoir
  split_ifs
  · exact hq
  · exact fun _ _ => ⟨le_rfl,zero_le_one⟩

lemma calibratedCountCutoff_le_targetCountCutoff (m : ℕ) : calibratedCountCutoff m≤targetCountCutoff m := by
  unfold calibratedCountCutoff targetCountCutoff
  linarith

lemma empirical_initial_continuation_eq {n m : ℕ} [NeZero m] (q : Reservoir n m) {z : ℝ} (hz : 0≤z) :
    (totalEmpiricalInstance q).continuationValue Finset.univ 1 1 z=optimalScalarValue (totalEmpiricalInstance q) 1 z := by
  rw [Instance.continuationValue,mul_one]
  exact ((totalEmpiricalInstance q).optimalScalarValue_eq_restrictTo_of_zero_outside Finset.univ
    (totalEmpiricalInstance_integrable q) (by simp) zero_le_one hz).symm

theorem calibrationKeyTargetCall_correct {n m : ℕ} [NeZero m]
    (h p : ℝ) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1)
    (q : Reservoir n m) (hq : ∀ i l,q i l∈Icc (0:ℝ) 1)
    (hc : (totalEmpiricalInstance q).positiveCount≤targetCountCutoff m)
    (z : ℝ) (hz : z∈Icc (0:ℝ) 4) :
    (calibrationKeyPlannerSeedLaw n m h p hp).real {s | h < |calibrationKeyTargetCall h p hp q z s-
      optimalScalarValue (totalEmpiricalInstance q) 1 z|}≤p := by
  have hCall := calibrationKeyPlannerCall_correct h p hh hp q hq hc Finset.univ 1 z ⟨zero_le_one,le_rfl⟩ hz
  simpa only [calibrationKeyTargetCall,empirical_initial_continuation_eq q hz.1] using hCall

end ProphetSecretary.Statistics.Calibration
