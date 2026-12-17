import ProphetSecretary.FixedHorizon.TargetNear
import ProphetSecretary.Statistics.DiscreteGapDiameter

/-! # The empirical target when the total first moment is large -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
variable {n m : ℕ} [NeZero m]

lemma empiricalTarget_coarse (P : Instance n)
    (hc : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo r : ℝ}
    (hlo : 0 < lo) (hl : lo ≤ 1/4) (hr : 0 < r) :
    lo*(P.intervalScalarRatio lo (1/4)-optimalCompetitiveRatio) ≤
      100*((∫ a, empiricalTarget lo (1/4) a ∂P.trainingCoordinateLaw m)-optimalCompetitiveRatio)
      + r + (1/r)*(9/(m:ℝ)) := by
  have hP := P.integrable_maximum_of_bounded hc
  obtain ⟨z,hz,hmin,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hl
  let π := P.valuePolicy (w:=1) (c:=z) hP zero_le_one (hlo.le.trans hz.1)
  let Γ := P.intervalScalarRatio lo (1/4)
  let C := optimalCompetitiveRatio
  let ν := P.trainingCoordinateLaw m
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let H := empiricalTarget (n:=n) (m:=m) lo (1/4)
  let B := targetCentered (m:=m) P π z Γ
  let D := fun a : Fin n × Fin m → ℝ => π.expectedDuration (trainingInstance a)-π.expectedDuration P
  have hiH : Integrable H ν := empiricalTarget_integrable P hlo hl
  obtain ⟨hiB,hB⟩ := targetCentered_mean (m:=m) P π z Γ hc
  obtain ⟨hiD,hD⟩ := target_duration_variance (m:=m) π P hc
  have hp : ∀ᵐ a ∂ν, lo*(Γ-C)+B a ≤ 100*(H a-C)+r+(1/r)*D a^2 := by
    filter_upwards [P.trainingCoordinates_bounded (k:=m) hc] with a ha
    let Q := trainingInstance a
    have hQcap : ∀ i,∀ᵐ t ∂Q.law i,t ≤ 1 := totalEmpiricalInstance_bounded _ zero_le_one ha
    have hQ := Q.integrable_maximum_of_bounded hQcap
    obtain ⟨x,hx,hxmin,_⟩ := Q.exists_intervalScalarRatio_minimizer hQ hlo hl
    have hs : lo*(Γ-C)+B a+(x-z)*D a ≤ scalarGap Q 1 x :=
      target_support_instance P Q hP hQ hlo hz hx hmin
    have he : scalarGap Q 1 x ≤ 100*(H a-C) :=
      empiricalTarget_gap Q hQ hlo (by norm_num) hx hxmin (Q.expectedMaximum_le_of_bounded zero_le_one hQcap)
    have hw : (x-z)^2 ≤ 1 := by nlinarith [hx.1,hx.2,hz.1,hz.2]
    linarith only [hs,he,target_young (x:=x-z) (y:=D a) hr,mul_le_mul_of_nonneg_left hw hr.le]
  have hu : Integrable (fun a => 100*(H a-C)) ν := (hiH.sub (integrable_const C)).const_mul _
  have hav := integral_mono_ae ((integrable_const (lo*(Γ-C))).add hiB)
    ((hu.add (integrable_const r)).add (hiD.const_mul (1/r))) hp
  change (∫ a, lo*(Γ-C)+B a ∂ν) ≤ ∫ a, 100*(H a-C)+r+(1/r)*D a^2 ∂ν at hav
  rw [integral_add (integrable_const _) hiB,integral_const,probReal_univ,one_smul,
    integral_add (f:=fun a => 100*(H a-C)+r) (g:=fun a => (1/r)*D a^2) (hu.add (integrable_const r)) (hiD.const_mul _), integral_add hu (integrable_const r),
    integral_const_mul,integral_const_mul,integral_sub hiH (integrable_const C),
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at hav
  rw [hB,add_zero] at hav
  exact hav.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by positivity)))

lemma far_ratio_floor (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hM : P.expectedMaximum ≤ 1/64) {lo η : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
    (hfloor : ∀ z ∈ Icc lo (1/4:ℝ),
      η/(1+P.positiveCount) < normalizedScalarGap P (normalizedCoefficient z)) :
    η/(1+P.positiveCount) ≤ P.intervalScalarRatio lo (1/4) - optimalCompetitiveRatio := by
  obtain ⟨z,hz,hmin,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hl
  have hn := sub_nonneg.mpr (P.intervalScalarRatio_bounds hP hlo hl).1
  have hu := population_gap_eq P hlo hz hmin
  have he := normalizedScalarGap_duration_identity P hP (hlo.le.trans hz.1)
  have hz0 := hlo.le.trans hz.1
  have h0 := normalizedScalarGap_nonnegative P hP (lam:=1/(1+z))
    ⟨by positivity, (div_le_one (by positivity : 0 < 1+z)).mpr (by linarith)⟩
  have hlower := hfloor z hz
  unfold normalizedCoefficient at hlower
  unfold scalarGap at hu
  linarith only [hlower,he,hu,mul_nonneg (hlo.le.trans hz.1) h0,
    mul_le_of_le_one_right hn (show P.expectedMaximum+z ≤ 1 by linarith [hz.2])]

end ProphetSecretary.FixedHorizon
