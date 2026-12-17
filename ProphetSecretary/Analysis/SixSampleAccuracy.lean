import ProphetSecretary.Analysis.SixSampleBiasBound
import ProphetSecretary.Analysis.SixSamplePairError
import ProphetSecretary.Analysis.SixSampleVariance
import ProphetSecretary.Analysis.SixSampleRate

/-! # Mean-square accuracy of the six-sample estimator -/

open MeasureTheory ProbabilityTheory

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

lemma sixSample_mean_square_step (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (hLip : ∀ x y, LipschitzWith 1 (D.payoff x y))
    (v : State → ℝ) (hv : Measurable v) (hvb : ∀ x, |v x|≤5)
    (hExact : ∀ x, D.isEmpty x=true → D.emptyValue x=v x)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (Eu El : ℝ)
    (hEu0 : 0≤Eu) (hEl0 : 0≤El)
    (hEu : ∀ y, (∫ t, (sixSampleEstimate D (r+1) y t-v y)^2 ∂sixSampleTreeLaw μ (r+1))≤Eu)
    (hEl : ∀ y, (∫ t, (sixSampleEstimate D r y t-v y)^2 ∂sixSampleTreeLaw μ r)≤El)
    (x : State)
    (hfix : D.isEmpty x=false → v x=D.offset x+(1/4)*∫ s, D.payoff x (D.sample x s) (v (D.child x (D.sample x s))) ∂μ) :
    (∫ t, (sixSampleEstimate D (r+2) x t-v x)^2 ∂sixSampleTreeLaw μ (r+2))≤Eu/4+El/48 := by
  by_cases he : D.isEmpty x=true
  · have hz : (fun t : SixSampleTree Seed (r+2) => (sixSampleEstimate D (r+2) x t-v x)^2)=fun _ => 0 := by
      funext t
      rw [sixSampleEstimate_empty D _ _ he,hExact x he,sub_self,zero_pow (by decide)]
    rw [hz,integral_zero]
    positivity
  · have hx : D.isEmpty x=false := Bool.eq_false_iff.mpr he
    have hV := variance_sixSample_step D hD hEmpty hOffset hPay μ r x hx
    have hP := variance_le_sq_error (sixSampleTreeLaw μ (r+1))
      (memLp_sixSampleEstimate D hD hEmpty hOffset hPay μ (r+1) x) (v x)
    have hC := (variance_le_expectation_sq (memLp_sixSampleCorrection D hD hPay μ r x).aestronglyMeasurable).trans
      (integral_sixSampleCorrection_sq_le D hD hEmpty hOffset hPay hLip v hv hvb μ r Eu El hEu hEl x)
    have hB := sixSample_sq_bias_le D hD hEmpty hOffset hPay hLip v hv hvb μ (r+1) Eu hEu x hx (hfix hx)
    have hi := memLp_sixSampleEstimate D hD hEmpty hOffset hPay μ (r+2) x
    have hMom := variance_eq_sub (hi.sub (memLp_const (v x)))
    change variance (fun t => sixSampleEstimate D (r+2) x t-v x) (sixSampleTreeLaw μ (r+2))=
      (∫ t, (sixSampleEstimate D (r+2) x t-v x)^2 ∂sixSampleTreeLaw μ (r+2))-
        (∫ t, sixSampleEstimate D (r+2) x t-v x ∂sixSampleTreeLaw μ (r+2))^2 at hMom
    rw [variance_sub_const hi.aestronglyMeasurable,integral_sub (hi.integrable (by norm_num)) (integrable_const (v x))] at hMom
    simp only [integral_const,probReal_univ,one_smul] at hMom
    have hPb := hP.trans (hEu x)
    linarith only [hMom,hV,hPb,hC,hB]

/-- The actual independent-tree estimator satisfies `alg:mlmc-rate`.
The initial waiting-error premise is the quarter-sized correction in the
weighted fixed-point equation. -/
theorem integral_sixSampleEstimate_sq_error_le (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (hLip : ∀ x y, LipschitzWith 1 (D.payoff x y))
    (v : State → ℝ) (hv : Measurable v) (hvb : ∀ x, |v x|≤5)
    (hExact : ∀ x, D.isEmpty x=true → D.emptyValue x=v x)
    (μ : Measure Seed) [IsProbabilityMeasure μ]
    (hfix : ∀ x, D.isEmpty x=false → v x=D.offset x+
      (1/4)*∫ s, D.payoff x (D.sample x s) (v (D.child x (D.sample x s))) ∂μ)
    :
    ∀ r x, (∫ t, (sixSampleEstimate D r x t-v x)^2 ∂sixSampleTreeLaw μ r)≤(1/3:ℝ)^r/16 := by
  have hWait (x : State) : |(if D.isEmpty x then D.emptyValue x else D.offset x)-v x|≤1/4 := by
    by_cases he : D.isEmpty x=true
    · rw [if_pos he,hExact x he,sub_self,abs_zero]
      norm_num
    · have hx : D.isEmpty x=false := Bool.eq_false_iff.mpr he
      rw [if_neg he,hfix x hx]
      have hB := norm_integral_le_of_norm_le_const (μ := μ) (C := (1:ℝ))
        (ae_of_all _ (fun s => show ‖D.payoff x (D.sample x s) (v (D.child x (D.sample x s)))‖≤1 by
          rw [Real.norm_eq_abs]
          have h := hPay x (D.sample x s) (v (D.child x (D.sample x s)))
          exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩))
      simp only [Real.norm_eq_abs,probReal_univ,mul_one] at hB
      have heq (a b : ℝ) : a-(a+(1/4)*b)=-(1/4)*b := by ring
      rw [heq,abs_mul,show |-(1/4:ℝ)|=1/4 by norm_num]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤1/4)
  have h₀ (x : State) : (∫ t, (sixSampleEstimate D 0 x t-v x)^2 ∂sixSampleTreeLaw μ 0)≤1/16 := by
    rw [sixSampleTreeLaw,integral_dirac]
    change ((if D.isEmpty x then D.emptyValue x else D.offset x)-v x)^2≤_
    have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/4)).2 (hWait x)
    simpa only [sq_abs,show (1/4:ℝ)^2=1/16 by norm_num] using h
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro x; simpa using h₀ x
  | one =>
    intro x
    by_cases he : D.isEmpty x=true
    · have hz : (fun t : SixSampleTree Seed 1 => (sixSampleEstimate D 1 x t-v x)^2)=fun _ => 0 := by
        funext t
        rw [sixSampleEstimate_empty D _ _ he,hExact x he,sub_self,zero_pow (by decide)]
      rw [hz,integral_zero]
      norm_num
    · have hx : D.isEmpty x=false := Bool.eq_false_iff.mpr he
      have hV := variance_sixSample_one_le D hD hPay μ x hx
      have hB := sixSample_sq_bias_le D hD hEmpty hOffset hPay hLip v hv hvb μ 0 (1/16) h₀ x hx (hfix x hx)
      have hi := memLp_sixSampleEstimate D hD hEmpty hOffset hPay μ 1 x
      have hMom := variance_eq_sub (hi.sub (memLp_const (v x)))
      change variance (fun t => sixSampleEstimate D 1 x t-v x) (sixSampleTreeLaw μ 1)=
        (∫ t, (sixSampleEstimate D 1 x t-v x)^2 ∂sixSampleTreeLaw μ 1)-
          (∫ t, sixSampleEstimate D 1 x t-v x ∂sixSampleTreeLaw μ 1)^2 at hMom
      rw [variance_sub_const hi.aestronglyMeasurable,integral_sub (hi.integrable (by norm_num)) (integrable_const (v x))] at hMom
      simp only [integral_const,probReal_univ,one_smul] at hMom
      norm_num only [pow_one] at ⊢
      linarith only [hV,hB,hMom]
  | more r ih₀ ih₁ =>
    intro x
    have h := sixSample_mean_square_step D hD hEmpty hOffset hPay hLip v hv hvb hExact μ r
      ((1/3:ℝ)^(r+1)/16) ((1/3:ℝ)^r/16) (by positivity) (by positivity) ih₁ ih₀ x (hfix x)
    have hp : 0≤(1/3:ℝ)^r := by positivity
    simp only [show r+2=(r+1)+1 from rfl,pow_succ] at h ⊢
    nlinarith only [h,hp]

end ProphetSecretary.Analysis
