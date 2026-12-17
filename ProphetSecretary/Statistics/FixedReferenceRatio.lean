import ProphetSecretary.Statistics.TrueDesignValueMoments
import ProphetSecretary.Statistics.EmpiricalMaximumVariance
import ProphetSecretary.Model.IntervalScalarRatio
import ProphetSecretary.Statistics.CalibrationNumericalTarget

/-!
# Signed ratio error at a fixed true coefficient

The reference coefficient is fixed before training. Both numerator and
benchmark in the empirical ratio use the same product empirical law.
The denominator is positive even for a zero-maximum auxiliary instance.
-/

set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ} [NeZero m]

noncomputable def fixedReferenceValueError (P : Instance n) (z : ℝ) (a : (Fin n × Fin m) → ℝ) : ℝ :=
  optimalScalarValue (trainingInstance a) 1 z-optimalScalarValue P 1 z

noncomputable def fixedReferenceMaximumError (P : Instance n) (a : (Fin n × Fin m) → ℝ) : ℝ :=
  (trainingInstance a).expectedMaximum-P.expectedMaximum

noncomputable def fixedReferenceRatioError (P : Instance n) (z : ℝ) (a : (Fin n × Fin m) → ℝ) : ℝ :=
  (trainingInstance a).durationScalarRatio z-P.durationScalarRatio z

lemma measurable_fixedReferenceValueError (P : Instance n) {z : ℝ} (hz : 0≤z) :
    Measurable (fixedReferenceValueError (m:=m) P z) :=
  (measurable_optimalScalarValue_totalEmpirical (y:=fun a : (Fin n × Fin m) → ℝ => reservoirCoordinates.symm a)
    (w:=fun _ => 1) (c:=fun _ => z) (fun i j => measurable_pi_apply (i,j)) measurable_const measurable_const
    (fun _ => by norm_num) (fun _ => hz)).sub measurable_const

lemma measurable_fixedReferenceMaximumError (P : Instance n) :
    Measurable (fixedReferenceMaximumError (m:=m) P) :=
  measurable_empiricalExpectedMaximum.sub measurable_const

lemma measurable_fixedReferenceRatioError (P : Instance n) {z : ℝ} (hz : 0≤z) :
    Measurable (fixedReferenceRatioError (m:=m) P z) := by
  have hV := measurable_optimalScalarValue_totalEmpirical (y:=fun a : (Fin n × Fin m) → ℝ => reservoirCoordinates.symm a)
    (w:=fun _ => 1) (c:=fun _ => z) (fun i j => measurable_pi_apply (i,j)) measurable_const measurable_const
    (fun _ => by norm_num) (fun _ => hz)
  exact (hV.div (measurable_empiricalExpectedMaximum.add_const z)).sub measurable_const

lemma fixedReferenceRatioError_abs_le_one (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0<z) (a : (Fin n × Fin m) → ℝ) :
    |fixedReferenceRatioError P z a|≤1 := by
  have hQ := (trainingInstance a).durationScalarRatio_bounds_of_pos (totalEmpiricalInstance_integrable _) hz
  have hR := P.durationScalarRatio_bounds_of_pos hP hz
  have hC := optimalCompetitiveRatio_nonnegative
  rw [abs_le]
  unfold fixedReferenceRatioError
  constructor <;> linarith

lemma integrable_fixedReferenceRatioError_pow (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0<z) (p : ℕ) :
    Integrable (fun a : (Fin n × Fin m) → ℝ => fixedReferenceRatioError P z a^p) (P.trainingCoordinateLaw m) :=
  integrable_pow_of_bound (measurable_fixedReferenceRatioError P hz.le) zero_le_one
    (Filter.Eventually.of_forall (fixedReferenceRatioError_abs_le_one P hP hz)) p

lemma fixedReferenceRatioError_identity (P : Instance n) {z : ℝ} (hz : 0<z) (a : (Fin n × Fin m) → ℝ) :
    ((trainingInstance a).expectedMaximum+z)*fixedReferenceRatioError P z a=
      fixedReferenceValueError P z a-P.durationScalarRatio z*fixedReferenceMaximumError P a := by
  have hP : P.expectedMaximum+z≠0 := ne_of_gt (by linarith only [P.expectedMaximum_nonnegative,hz])
  have hQ : (trainingInstance a).expectedMaximum+z≠0 := ne_of_gt (by linarith only [(trainingInstance a).expectedMaximum_nonnegative,hz])
  unfold fixedReferenceRatioError fixedReferenceValueError fixedReferenceMaximumError Instance.durationScalarRatio
  field_simp
  ring

lemma fixedReferenceRatioError_secondMoment_pointwise (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo z : ℝ} (hlo : 0<lo) (hz : lo≤z)
    (a : (Fin n × Fin m) → ℝ) :
    fixedReferenceRatioError P z a^2≤
      (2/lo^2)*(fixedReferenceValueError P z a^2+fixedReferenceMaximumError P a^2) := by
  have hz0 := hlo.trans_le hz
  have hγ := P.durationScalarRatio_bounds_of_pos hP hz0
  have hγ0 := optimalCompetitiveRatio_nonnegative.trans hγ.1
  have hγSq : (P.durationScalarRatio z)^2≤1 := by nlinarith
  have hD : lo≤(trainingInstance a).expectedMaximum+z := by linarith only [(trainingInstance a).expectedMaximum_nonnegative,hz]
  have hDSq := pow_le_pow_left₀ hlo.le hD 2
  have hScaled := mul_le_mul_of_nonneg_right hDSq (sq_nonneg (fixedReferenceRatioError P z a))
  have he := congrArg (fun x : ℝ => x^2) (fixedReferenceRatioError_identity P hz0 a)
  rw [mul_pow] at he
  have hγM := mul_le_mul_of_nonneg_right hγSq (sq_nonneg (fixedReferenceMaximumError P a))
  have hNum : (fixedReferenceValueError P z a-P.durationScalarRatio z*fixedReferenceMaximumError P a)^2≤
      2*(fixedReferenceValueError P z a^2+fixedReferenceMaximumError P a^2) := by
    nlinarith [sq_nonneg (fixedReferenceValueError P z a+P.durationScalarRatio z*fixedReferenceMaximumError P a)]
  have h := hScaled.trans (he.trans_le hNum)
  calc
    _ ≤ (2*(fixedReferenceValueError P z a^2+fixedReferenceMaximumError P a^2))/lo^2 :=
      (le_div_iff₀ (sq_pos_of_pos hlo)).mpr (by simpa only [mul_comm] using h)
    _ = _ := by ring

end ProphetSecretary.Statistics.Calibration
