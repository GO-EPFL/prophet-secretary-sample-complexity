import ProphetSecretary.Model.QuantitativeBoundarySlack
import ProphetSecretary.Model.ScalarClamp

/-!
# Explicit scalar endpoints for discrete calibration

The lower coefficient is the paper's `μ₀d₀/4`, with
`d₀=μ₀²/2¹⁷`. The reward endpoint gap pays for the exceptional first
category in the discrete calibration master inequality.
-/

open MeasureTheory Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

noncomputable def discreteBoundarySlack (μ₀ : ℝ) : ℝ := μ₀^2/2^17
noncomputable def discreteLowerCoefficient (μ₀ : ℝ) : ℝ := μ₀*discreteBoundarySlack μ₀/4
noncomputable def discreteUpperRewardWeight (μ₀ : ℝ) : ℝ :=1/(1+discreteLowerCoefficient μ₀)

lemma discreteLowerCoefficient_bounds {μ₀ : ℝ} (hμ₀ : 0<μ₀) (hμ₀Hi : μ₀≤1/64) :
    discreteLowerCoefficient μ₀∈Ioo (0:ℝ) (1/4) := by
  have hμ01 : μ₀≤1 := hμ₀Hi.trans (by norm_num)
  have hδ0 : 0<discreteBoundarySlack μ₀ := by unfold discreteBoundarySlack; positivity
  have hδ1 : discreteBoundarySlack μ₀≤1/2^17 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  unfold discreteLowerCoefficient
  refine ⟨by positivity,?_⟩
  have h := mul_le_mul_of_nonneg_right hμ01 hδ0.le
  norm_num at hδ1
  nlinarith

lemma discreteUpperRewardWeight_bounds {μ₀ : ℝ} (hμ₀ : 0<μ₀) (hμ₀Hi : μ₀≤1/64) :
    discreteUpperRewardWeight μ₀∈Ioo (4/5:ℝ) 1 := by
  have hz := discreteLowerCoefficient_bounds hμ₀ hμ₀Hi
  unfold discreteUpperRewardWeight
  constructor
  · apply (lt_div_iff₀ (by linarith only [hz.1] : 0<1+discreteLowerCoefficient μ₀)).mpr
    linarith only [hz.2]
  · exact (div_lt_one (by linarith only [hz.1] : 0<1+discreteLowerCoefficient μ₀)).mpr (by linarith only [hz.1])

/-- The explicit lower coefficient is paid by half the normalized
reward endpoint gap, uniformly in the finite instance size. -/
theorem discreteLowerCoefficient_endpoint_gap (μ μ₀ : ℝ) (hμ₀ : 0<μ₀)
    (hμ₀μ : μ₀≤μ) (hμ₀Hi : μ₀≤1/64) {n : ℕ} (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hMean : μ≤P.expectedMaximum) :
    discreteBoundarySlack μ₀/2≤normalizedScalarGap P (discreteUpperRewardWeight μ₀) ∧
      discreteLowerCoefficient μ₀≤(μ/2)*normalizedScalarGap P (discreteUpperRewardWeight μ₀) := by
  have hb := discreteUpperRewardWeight_bounds hμ₀ hμ₀Hi
  have hbI : discreteUpperRewardWeight μ₀∈Icc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)≤4/5).trans hb.1.le,hb.2.le⟩
  have hz := discreteLowerCoefficient_bounds hμ₀ hμ₀Hi
  have hμ01 : μ₀≤1 := hμ₀Hi.trans (by norm_num)
  have hδ0 : 0≤discreteBoundarySlack μ₀ := by unfold discreteBoundarySlack; positivity
  have hδ : discreteBoundarySlack μ₀≤normalizedScalarGap P 1 := by
    rw [normalizedScalarGap_one]
    simpa only [discreteBoundarySlack,mul_one] using P.reward_boundary_gap_explicit (by norm_num : (0:ℝ)<1) hμ₀ hcap (hμ₀μ.trans hMean)
  have hLip := normalizedScalarGap_weight_lipschitz_of_bounded P (H:=1) (by norm_num) hcap hbI (by norm_num : (1:ℝ)∈Icc 0 1)
  have hWidth : 1-discreteUpperRewardWeight μ₀≤discreteLowerCoefficient μ₀ := by
    unfold discreteUpperRewardWeight
    have hd : 0<1+discreteLowerCoefficient μ₀ := by linarith only [hz.1]
    have he : 1-1/(1+discreteLowerCoefficient μ₀)=discreteLowerCoefficient μ₀/(1+discreteLowerCoefficient μ₀) := by field_simp; ring
    rw [he]
    apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg (discreteLowerCoefficient μ₀)]
  have hGap : discreteBoundarySlack μ₀/2≤normalizedScalarGap P (discreteUpperRewardWeight μ₀) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2.le)] at hLip
    have h := (abs_le.mp hLip).1
    unfold discreteLowerCoefficient at hWidth
    have hμHalf : μ₀≤1/2 := hμ₀Hi.trans (by norm_num)
    have hScale := mul_le_mul_of_nonneg_right hμHalf hδ0
    norm_num at hLip h
    nlinarith
  refine ⟨hGap,?_⟩
  have hμ : 0<μ := hμ₀.trans_le hμ₀μ
  have h := mul_le_mul_of_nonneg_left hGap (by positivity : 0≤μ/2)
  unfold discreteLowerCoefficient
  have hμδ := mul_le_mul_of_nonneg_right hμ₀μ hδ0
  nlinarith

end ProphetSecretary.Statistics.Calibration
