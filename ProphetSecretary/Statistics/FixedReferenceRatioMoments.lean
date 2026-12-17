import ProphetSecretary.Statistics.FixedReferenceRatio
import ProphetSecretary.Statistics.EmpiricalOptimismRate

/-!
# First and second moments of the signed empirical reference ratio

The coefficient is deterministic. True-design value mean-square error
and unbiased empirical maxima control the ratio variance. The signed
mean uses fixed-coefficient optimism and the denominator covariance.
-/

set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ} [NeZero m]

lemma fixedReferenceValueError_abs_le_one_ae (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) {z : ℝ} (hz : 0≤z) :
    ∀ᵐ a ∂P.trainingCoordinateLaw m,|fixedReferenceValueError P z a|≤1 := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hM := P.expectedMaximum_le_of_bounded zero_le_one hcap
  have hVP := optimalScalarValue_le_benchmark P hP zero_le_one hz
  have hVP0 := durationWeight_le_optimalScalarValue P hP zero_le_one hz
  filter_upwards [P.empiricalExpectedMaximum_abs_le_ae (k:=m) 1 hcap] with a ha
  have hQ := totalEmpiricalInstance_integrable (reservoirCoordinates.symm a)
  have hVQ := optimalScalarValue_le_benchmark (trainingInstance a) hQ zero_le_one hz
  have hVQ0 := durationWeight_le_optimalScalarValue (trainingInstance a) hQ zero_le_one hz
  have hMQ : (trainingInstance a).expectedMaximum≤1 := (le_abs_self _).trans ha
  simp only [one_mul] at hVP hVQ
  rw [abs_le]
  unfold fixedReferenceValueError
  constructor <;> linarith

lemma fixedReferenceMaximumError_abs_le_one_ae (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) :
    ∀ᵐ a ∂P.trainingCoordinateLaw m,|fixedReferenceMaximumError P a|≤1 := by
  have hM := P.expectedMaximum_le_of_bounded zero_le_one hcap
  filter_upwards [P.empiricalExpectedMaximum_abs_le_ae (k:=m) 1 hcap] with a ha
  have hMQ0 := (trainingInstance a).expectedMaximum_nonnegative
  have hMQ1 : (trainingInstance a).expectedMaximum≤1 := (le_abs_self _).trans ha
  rw [abs_le]
  unfold fixedReferenceMaximumError
  constructor <;> linarith [P.expectedMaximum_nonnegative]

lemma integrable_fixedReferenceValueError_pow (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) {z : ℝ} (hz : 0≤z) (r : ℕ) :
    Integrable (fun a : (Fin n × Fin m) → ℝ => fixedReferenceValueError P z a^r) (P.trainingCoordinateLaw m) :=
  integrable_pow_of_bound (measurable_fixedReferenceValueError P hz) zero_le_one (fixedReferenceValueError_abs_le_one_ae P hcap hz) r

lemma integrable_fixedReferenceMaximumError_pow (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (r : ℕ) :
    Integrable (fun a : (Fin n × Fin m) → ℝ => fixedReferenceMaximumError P a^r) (P.trainingCoordinateLaw m) :=
  integrable_pow_of_bound (measurable_fixedReferenceMaximumError P) zero_le_one (fixedReferenceMaximumError_abs_le_one_ae P hcap) r

lemma integral_fixedReferenceMaximumError_zero (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) :
    (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceMaximumError P a ∂P.trainingCoordinateLaw m)=0 := by
  change (∫ a : (Fin n × Fin m) → ℝ,empiricalExpectedMaximum a-P.expectedMaximum ∂P.trainingCoordinateLaw m)=0
  rw [integral_sub ((P.memLp_empiricalExpectedMaximum (k:=m) 1 hcap 1).integrable (by norm_num)) (integrable_const _),P.integral_empiricalExpectedMaximum 1 hcap]
  simp

lemma fixedReferenceMaximumError_secondMoment (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) :
    (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceMaximumError P a^2 ∂P.trainingCoordinateLaw m)≤1/(m:ℝ) := by
  have h := P.variance_empiricalExpectedMaximum_le_mean_div_samples (k:=m) hcap
  rw [variance_eq_integral measurable_empiricalExpectedMaximum.aemeasurable,P.integral_empiricalExpectedMaximum 1 hcap] at h
  exact h.trans (div_le_div_of_nonneg_right (P.expectedMaximum_le_of_bounded zero_le_one hcap) (Nat.cast_nonneg m))

lemma fixedReferenceValueError_secondMoment (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) {z : ℝ} (hz : 0≤z) :
    (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceValueError P z a^2 ∂P.trainingCoordinateLaw m)≤4/(m:ℝ) := by
  have h := empiricalScalarValue_meanSquare_trueDesign (k:=m) P hcap hz
  have hV := optimalScalarValue_le_benchmark P (P.integrable_maximum_of_bounded hcap) zero_le_one hz
  simp only [one_mul] at hV
  have hM := P.expectedMaximum_le_of_bounded zero_le_one hcap
  exact h.trans (div_le_div_of_nonneg_right (by linarith : 4*(optimalScalarValue P 1 z-z)≤4) (Nat.cast_nonneg m))

/-- Dimension-free second moment of the actual signed ratio error. -/
theorem fixedReferenceRatioError_secondMoment (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo z : ℝ} (hlo : 0<lo) (hz : lo≤z) :
    (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceRatioError P z a^2 ∂P.trainingCoordinateLaw m)≤10/(lo^2*(m:ℝ)) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hz0 := hlo.trans_le hz
  have hV := integrable_fixedReferenceValueError_pow (m:=m) P hcap hz0.le 2
  have hM := integrable_fixedReferenceMaximumError_pow (m:=m) P hcap 2
  have h := integral_mono (integrable_fixedReferenceRatioError_pow P hP hz0 2)
    ((hV.add hM).const_mul (2/lo^2)) (fixedReferenceRatioError_secondMoment_pointwise P hP hlo hz)
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add hV hM] at h
  calc
    _ ≤ (2/lo^2)*((∫ a : (Fin n × Fin m) → ℝ,fixedReferenceValueError P z a^2 ∂P.trainingCoordinateLaw m)+
      ∫ a : (Fin n × Fin m) → ℝ,fixedReferenceMaximumError P a^2 ∂P.trainingCoordinateLaw m) := h
    _ ≤ (2/lo^2)*(4/(m:ℝ)+1/(m:ℝ)) := mul_le_mul_of_nonneg_left
      (add_le_add (fixedReferenceValueError_secondMoment P hcap hz0.le) (fixedReferenceMaximumError_secondMoment P hcap)) (by positivity)
    _ = _ := by ring

noncomputable def fixedReferenceRatioMeanConstant (lo hi : ℝ) : ℝ :=
  (empiricalCandidateRegretConstant lo hi+(10/lo^2+1)/2)/lo

/-- The signed mean retains the fixed-weight inverse-linear optimism rate. -/
theorem fixedReferenceRatioError_mean (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo hi z : ℝ}
    (hlo : 0<lo) (hlh : lo≤hi) (hz : z∈Icc lo hi) :
    (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceRatioError P z a ∂P.trainingCoordinateLaw m)≤
      fixedReferenceRatioMeanConstant lo hi*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hz0 := hlo.trans_le hz.1
  have hWI : Integrable (fixedReferenceRatioError (m:=m) P z) (P.trainingCoordinateLaw m) := by
    simpa only [pow_one] using integrable_fixedReferenceRatioError_pow (m:=m) P hP hz0 1
  have hVI : Integrable (fixedReferenceValueError (m:=m) P z) (P.trainingCoordinateLaw m) := by
    simpa only [pow_one] using integrable_fixedReferenceValueError_pow (m:=m) P hcap hz0.le 1
  have hMI : Integrable (fixedReferenceMaximumError (m:=m) P) (P.trainingCoordinateLaw m) := by
    simpa only [pow_one] using integrable_fixedReferenceMaximumError_pow (m:=m) P hcap 1
  have hMWm := (measurable_fixedReferenceMaximumError (m:=m) P).mul (measurable_fixedReferenceRatioError (m:=m) P hz0.le)
  have hMWI : Integrable (fun a : (Fin n × Fin m) → ℝ => fixedReferenceMaximumError P a*fixedReferenceRatioError P z a) (P.trainingCoordinateLaw m) := by
    apply Integrable.of_bound hMWm.aestronglyMeasurable 1
    filter_upwards [fixedReferenceMaximumError_abs_le_one_ae P hcap] with a ha
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact (mul_le_mul ha (fixedReferenceRatioError_abs_le_one P hP hz0 a) (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have he (a : (Fin n × Fin m) → ℝ) :
      (P.expectedMaximum+z)*fixedReferenceRatioError P z a=
        fixedReferenceValueError P z a-P.durationScalarRatio z*fixedReferenceMaximumError P a-
          fixedReferenceMaximumError P a*fixedReferenceRatioError P z a := by
    have h := fixedReferenceRatioError_identity P hz0 a
    unfold fixedReferenceMaximumError at h ⊢
    nlinarith only [h]
  have hEq := congrArg (fun f : ((Fin n × Fin m) → ℝ) → ℝ => ∫ a,f a ∂P.trainingCoordinateLaw m) (funext he)
  rw [integral_const_mul,integral_sub
    (f:=fun a => fixedReferenceValueError P z a-P.durationScalarRatio z*fixedReferenceMaximumError P a)
    (g:=fun a => fixedReferenceMaximumError P a*fixedReferenceRatioError P z a)
    (hVI.sub (hMI.const_mul (P.durationScalarRatio z))) hMWI,
    integral_sub (f:=fixedReferenceValueError P z) (g:=fun a => P.durationScalarRatio z*fixedReferenceMaximumError P a)
      hVI (hMI.const_mul (P.durationScalarRatio z)),
    integral_const_mul,integral_fixedReferenceMaximumError_zero P hcap,mul_zero,sub_zero] at hEq
  have hYoung := integral_mono hMWI.neg
    (((integrable_fixedReferenceMaximumError_pow (m:=m) P hcap 2).add
      (integrable_fixedReferenceRatioError_pow (m:=m) P hP hz0 2)).div_const 2)
    (fun a => by
      change -(fixedReferenceMaximumError P a*fixedReferenceRatioError P z a)≤
        (fixedReferenceMaximumError P a^2+fixedReferenceRatioError P z a^2)/2
      nlinarith [sq_nonneg (fixedReferenceMaximumError P a+fixedReferenceRatioError P z a)])
  simp only [Pi.neg_apply,Pi.add_apply] at hYoung
  rw [integral_neg,integral_div,integral_add (integrable_fixedReferenceMaximumError_pow P hcap 2)
    (integrable_fixedReferenceRatioError_pow P hP hz0 2)] at hYoung
  have hCov : -(∫ a : (Fin n × Fin m) → ℝ,fixedReferenceMaximumError P a*fixedReferenceRatioError P z a ∂P.trainingCoordinateLaw m)≤
      ((1+10/lo^2)/2)/(m:ℝ) := by
    apply hYoung.trans
    have hMom := add_le_add (fixedReferenceMaximumError_secondMoment (m:=m) P hcap)
      (fixedReferenceRatioError_secondMoment (m:=m) P hcap hlo hz.1)
    exact (div_le_div_of_nonneg_right hMom (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hBias := (empiricalScalarValue_expected_optimism_bound (k:=m) P hcap hlo hlh hz).2
  have hVMean : (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceValueError P z a ∂P.trainingCoordinateLaw m)≤
      empiricalCandidateRegretConstant lo hi*P.totalFirstMoment*(1+P.totalFirstMoment)/(m:ℝ) := by
    change (∫ a : (Fin n × Fin m) → ℝ,optimalScalarValue (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z-optimalScalarValue P 1 z ∂P.trainingCoordinateLaw m)≤_
    rw [integral_sub (f:=fun a : (Fin n × Fin m) → ℝ => optimalScalarValue (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z) (g:=fun _ => optimalScalarValue P 1 z) (integrable_empiricalScalarValue_unit P hcap hz0.le) (integrable_const _)]
    simpa only [integral_const,probReal_univ,one_smul] using hBias
  have hD : 0<P.expectedMaximum+z := by linarith only [P.expectedMaximum_nonnegative,hz0]
  have hDlo : lo≤P.expectedMaximum+z := by linarith only [P.expectedMaximum_nonnegative,hz.1]
  have hC := (empiricalCandidateRegretConstant_positive hlo hlh).le
  have hS := P.totalFirstMoment_nonnegative
  let A := empiricalCandidateRegretConstant lo hi*P.totalFirstMoment*(1+P.totalFirstMoment)+(1+10/lo^2)/2
  have hA : 0≤A := by dsimp [A]; positivity
  have hBound : (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceRatioError P z a ∂P.trainingCoordinateLaw m)≤(A/(m:ℝ))/(P.expectedMaximum+z) := by
    apply (le_div_iff₀ hD).mpr
    have h := add_le_add hVMean hCov
    rw [mul_comm,hEq]
    calc
      _ = (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceValueError P z a ∂P.trainingCoordinateLaw m)+
          -(∫ a : (Fin n × Fin m) → ℝ,fixedReferenceMaximumError P a*fixedReferenceRatioError P z a ∂P.trainingCoordinateLaw m) := by ring
      _ ≤ empiricalCandidateRegretConstant lo hi*P.totalFirstMoment*(1+P.totalFirstMoment)/(m:ℝ)+((1+10/lo^2)/2)/(m:ℝ) := h
      _ = _ := by dsimp [A]; ring
  apply hBound.trans
  calc
    _ ≤ (A/(m:ℝ))/lo := div_le_div_of_nonneg_left (div_nonneg hA (Nat.cast_nonneg m)) hlo hDlo
    _ ≤ _ := by
      unfold fixedReferenceRatioMeanConstant
      dsimp [A]
      have hNumerator : empiricalCandidateRegretConstant lo hi*P.totalFirstMoment*(1+P.totalFirstMoment)+(1+10/lo^2)/2≤
          (empiricalCandidateRegretConstant lo hi+(10/lo^2+1)/2)*(1+P.totalFirstMoment*(1+P.totalFirstMoment)) := by
        nlinarith [mul_nonneg (show 0≤(10/lo^2+1)/2 by positivity) (mul_nonneg hS (by linarith : 0≤1+P.totalFirstMoment))]
      have hScaled := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hNumerator (Nat.cast_nonneg m)) hlo.le
      exact hScaled.trans_eq (by ring)

end ProphetSecretary.Statistics.Calibration
