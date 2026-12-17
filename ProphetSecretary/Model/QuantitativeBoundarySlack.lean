import ProphetSecretary.Model.CapExcessMoments
import ProphetSecretary.Model.CapStrictBonus
import ProphetSecretary.Model.TwoOfferCompetitiveBound

/-!
# An explicit reward-endpoint gap

Clipping transfers discarded excess to duration. The overlap estimate and
the strict cap bonus give a gap depending only on the cap and mean maximum.
-/
open MeasureTheory Set
open scoped Classical NNReal BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- `lem:boundary-slack`, with its stated dyadic constant. -/
theorem Instance.reward_boundary_gap_explicit (P : Instance n) {H mu : ℝ}
    (hH : 0<H) (hmu : 0<mu) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (hM : mu≤P.expectedMaximum) :
    mu^2/(2^17*H)≤optimalScalarValue P 1 0-optimalCompetitiveRatio*P.expectedMaximum := by
  let M := P.expectedMaximum
  let v := optimalScalarValue P 1 0
  let F := v-optimalCompetitiveRatio*M
  let h := P.clippingHeight 1 0
  let Q := P.cap h
  let e := P.tailSum h
  let Δ := e-M+Q.expectedMaximum
  let SS := ∑ i,(∫ x,tailValue h x ∂P.law i)^2
  have hP := P.integrable_maximum_of_bounded hcap
  have hQ := Q.integrable_maximum_of_bounded (P.cap_bounded h)
  have hMH : M≤H := P.expectedMaximum_le_of_bounded hH.le hcap
  have hmuH : mu≤H := hM.trans hMH
  have hv0 : 0≤v := optimalScalarValue_nonnegative P hP zero_le_one le_rfl
  have hvM : v≤M := by simpa only [one_mul,add_zero] using optimalScalarValue_le_benchmark P hP zero_le_one le_rfl
  have hh : (h:ℝ)=v := by simpa only [div_one] using P.clippingHeight_coe hP (by norm_num : (0:ℝ)<1) le_rfl
  have he0 : 0≤e := P.tailSum_nonnegative h
  have hclip : optimalScalarValue Q 1 e≤v := by
    simpa only [Instance.clippedDurationCoefficient,zero_add,one_mul] using
      P.clippedValue_le hP (by norm_num : (0:ℝ)<1) le_rfl
  have hev : e≤v := (durationWeight_le_optimalScalarValue Q hQ zero_le_one he0).trans hclip
  have heH : e≤H := hev.trans (hvM.trans hMH)
  have hQM : Q.expectedMaximum≤v := by
    simpa only [hh] using Q.expectedMaximum_le_of_bounded h.coe_nonneg (P.cap_bounded h)
  have hMe : M≤Q.expectedMaximum+e := P.expectedMaximum_le_cap_add_tailSum h hP
  have hΔ0 : 0≤Δ := by dsimp only [Δ]; linarith only [hMe]
  change mu^2/(2^17*H)≤F
  by_cases hsmall : F≤mu/8
  · have hv7 : v≤7*M/8 := by
      have hC := mul_le_mul_of_nonneg_right optimalCompetitiveRatio_le_threeQuarters P.expectedMaximum_nonnegative
      dsimp only [F] at hsmall
      linarith only [hsmall,hM,hC]
    have heM : M/8≤e := by linarith only [hv7,hMe,hQM]
    have hemu : mu/8≤e := (div_le_div_of_nonneg_right hM (by norm_num)).trans heM
    have hep : 0<e := (by positivity : (0:ℝ)<mu/8).trans_le hemu
    have hv7e : v≤7*e := by linarith only [hv7,heM]
    let π := Q.valuePolicy hQ zero_le_one he0
    have hopt := Q.valuePolicy_optimal hQ (by norm_num : (0:ℝ)<1) he0
    have htime := π.optimal_expectedDuration_half_interval Q h.coe_nonneg (P.cap_bounded h)
      (by norm_num : (0:ℝ)<1) hep hopt
    have hratio : (1:ℝ)/30≤e/(2*(e+2*(h:ℝ))) := by
      apply (le_div_iff₀ (by positivity : 0<2*(e+2*(h:ℝ)))).mpr
      rw [hh]
      linarith only [hv7e]
    have hT : 1/30≤π.expectedDuration Q := by
      apply hratio.trans
      simpa only [mul_one] using htime
    have hbonus := P.cap_optimizer_strict_bonus h hH hcap he0 rfl (by simpa only [hh] using hclip) hT
    have hover := P.cap_excess_squared_means h hH.le hcap heH
    change e^2-3*H*Δ≤SS at hover
    have hrob := globalScalar_inequality_of_integrable Q hQ zero_le_one he0
    have hbase : optimalCompetitiveRatio*(M+Δ)≤optimalScalarValue Q 1 e := by
      dsimp only [Δ]
      convert hrob using 1
      ring
    have hgap : optimalCompetitiveRatio*Δ+SS/(1800*H)≤F := by
      change optimalScalarValue Q 1 e+SS/(1800*H)≤v at hbonus
      dsimp only [F]
      linarith only [hbonus,hbase]
    have hscaled : 1800*H*(optimalCompetitiveRatio*Δ)+SS≤1800*H*F := by
      have h := mul_le_mul_of_nonneg_left hgap (by positivity : 0≤1800*H)
      have heq : (1800*H)*(optimalCompetitiveRatio*Δ+SS/(1800*H))=
          1800*H*(optimalCompetitiveRatio*Δ)+SS := by field_simp
      rw [heq] at h
      exact h
    have hC : 3*H*Δ≤1800*H*(optimalCompetitiveRatio*Δ) := by
      have hc := mul_le_mul_of_nonneg_left half_le_optimalCompetitiveRatio
        (mul_nonneg hH.le hΔ0)
      nlinarith only [hc,mul_nonneg hH.le hΔ0]
    have hsq : mu^2/64≤e^2 := by nlinarith only [hemu,he0,hmu.le]
    apply (div_le_iff₀ (by positivity : 0<2^17*H)).mpr
    nlinarith only [hover,hscaled,hC,hsq,hmu.le,sq_nonneg mu]
  · have hlarge : mu/8<F := lt_of_not_ge hsmall
    have hcmp : mu^2/(2^17*H)≤mu/8 := by
      apply (div_le_iff₀ (by positivity : 0<2^17*H)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hmuH hmu.le]
    exact hcmp.trans hlarge.le

end ProphetSecretary.Model
