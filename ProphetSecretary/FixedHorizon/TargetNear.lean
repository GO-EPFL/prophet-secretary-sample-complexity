import ProphetSecretary.FixedHorizon.TargetError

/-!
# Lower estimate for the empirical ratio on bounded first-moment classes

A pointwise Young inequality eliminates the empirical minimizer before
averaging. Two squared deviations account for all exceptional arrays.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

variable {n m : ℕ} [NeZero m]

lemma target_young {x y r : ℝ} (hr : 0 < r) :
    -(x*y) ≤ r*x^2 + (1/r)*y^2 := by
  apply le_of_mul_le_mul_left _ hr
  have he : r * (r*x^2 + 1/r*y^2) = (r*x)^2 + y^2 := by field_simp
  rw [he]
  nlinarith only [sq_nonneg (r*x+y),sq_nonneg (r*x),sq_nonneg y]

lemma target_young_support {r K G G₀ E D x B g lo T : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hrK : r*K ≤ lo/8) (hl : lo ≤ 1/2)
    (hG : 0 ≤ G) (hG₀ : 0 ≤ G₀) (hE : 0 ≤ E) (hT : G ≤ 100*T)
    (hsup : lo*g+B+x*D ≤ G)
    (hdist : x^2 ≤ K*(G₀+G)+E) :
    lo*g+B ≤ 200*T+(lo/8)*G₀+E+(1/r)*D^2 := by
  have hg1 := mul_le_mul_of_nonneg_right hrK hG₀
  have hg2 := mul_le_mul_of_nonneg_right (show r*K ≤ 1 by linarith only [hrK,hl]) hG
  have he := mul_le_of_le_one_left hE hr1
  have hy := target_young (x := x) (y := D) hr
  nlinarith only [hg1,hg2,he,hy,hsup,hT,mul_le_mul_of_nonneg_left hdist hr.le]

set_option maxHeartbeats 800000 in
theorem empiricalTarget_near {lo hi S μ K : ℝ}
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hlh : lo ≤ hi) (hμ : 0 < μ) (hK : 0 ≤ K)
    (hdiam : ∀ (n : ℕ) (Q : Instance n),
      (∀ i,∀ᵐ x ∂Q.law i,x ≤ 1) → Q.totalFirstMoment ≤ S+1 → μ/2 ≤ Q.expectedMaximum →
      ∀ z ∈ Icc lo (1/2:ℝ), ∀ x ∈ Icc lo (1/2:ℝ),
      (x-z)^2 ≤ K * (scalarGap Q 1 z + scalarGap Q 1 x))
    (P : Instance n) (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1)
    (hSum : P.totalFirstMoment ≤ S) (hMax : μ ≤ P.expectedMaximum) :
    let r := lo/(8*(K+1))
    let A := empiricalCandidateRegretConstant lo hi
    let L := (lo/8)*A*S*(1+S) + S + 4/μ^2 + 9/r
    (lo / 400) * (P.intervalScalarRatio lo hi - optimalCompetitiveRatio) - L / (m:ℝ) ≤
      (∫ a, empiricalTarget lo hi a ∂P.trainingCoordinateLaw m) - optimalCompetitiveRatio := by
  let r := lo/(8*(K+1))
  let A := empiricalCandidateRegretConstant lo hi
  have hA : 0 < A := empiricalCandidateRegretConstant_positive hlo hlh
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hrK : r*K ≤ lo/8 := by
    unfold r
    field_simp
    linarith
  have hP := P.integrable_maximum_of_bounded hc
  obtain ⟨z,hz,hmin,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hlh
  let π := P.valuePolicy (w:=1) (c:=z) hP zero_le_one (hlo.le.trans hz.1)
  let Γ := P.intervalScalarRatio lo hi
  let C := optimalCompetitiveRatio
  let g := Γ-C
  let ν := P.trainingCoordinateLaw m
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let H := empiricalTarget (n:=n) (m:=m) lo hi
  let B := targetCentered (m:=m) P π z Γ
  let G := fun a : Fin n × Fin m → ℝ => scalarGap (trainingInstance a) 1 z
  let D := fun a : Fin n × Fin m → ℝ => π.expectedDuration (trainingInstance a)-π.expectedDuration P
  let U := fun a : Fin n × Fin m → ℝ => (trainingInstance a).totalFirstMoment-P.totalFirstMoment
  let V := fixedReferenceMaximumError (m:=m) P
  have hiH : Integrable H ν := empiricalTarget_integrable P hlo hlh
  obtain ⟨hiB,hB⟩ := targetCentered_mean (m:=m) P π z Γ hc
  obtain ⟨hiG,hG⟩ := fixedGap_mean (m:=m) P hc hlo hhi hz hmin
  obtain ⟨hiD,hD⟩ := target_duration_variance (m:=m) π P hc
  obtain ⟨hiU,hU⟩ := target_first_moment_variance (m:=m) P hc
  have hiV := integrable_fixedReferenceMaximumError_pow (m:=m) P hc 2
  have hV := fixedReferenceMaximumError_secondMoment (m:=m) P hc
  let E := fun a => U a^2+(4/μ^2)*V a^2
  have hiE : Integrable E ν := hiU.add (hiV.const_mul _)
  let X := fun a => 200*(H a-C)+(lo/8)*G a
  have hiX : Integrable X ν := ((hiH.sub (integrable_const C)).const_mul 200).add (hiG.const_mul _)
  have hpoint : ∀ᵐ a ∂ν, lo*g+B a ≤ X a + E a + (1/r)*D a^2 := by
    filter_upwards [P.trainingCoordinates_bounded (k:=m) hc] with a ha
    let Q := trainingInstance a
    have hQcap : ∀ i,∀ᵐ t ∂Q.law i,t ≤ 1 := totalEmpiricalInstance_bounded _ zero_le_one ha
    have hQ := Q.integrable_maximum_of_bounded hQcap
    obtain ⟨x,hx,hxmin,_⟩ := Q.exists_intervalScalarRatio_minimizer hQ hlo hlh
    have hsupport := target_support_instance P Q hP hQ hlo hz hx hmin
    have hdist := target_distance hlo hhi hμ hK hdiam P Q hQcap hSum hMax hz hx
    rw [add_assoc (K*_)] at hdist
    exact target_young_support hr hr1 hrK (hlh.trans hhi)
      (scalarGap_nonnegative Q hQ zero_le_one (hlo.le.trans hx.1))
      (scalarGap_nonnegative Q hQ zero_le_one (hlo.le.trans hz.1))
      (by unfold E; positivity : 0 ≤ E a)
      (empiricalTarget_gap Q hQ hlo hhi hx hxmin (Q.expectedMaximum_le_of_bounded zero_le_one hQcap))
      hsupport hdist
  have hmean := integral_mono_ae ((integrable_const (lo*g)).add hiB)
    ((hiX.add hiE).add (hiD.const_mul (1/r))) hpoint
  change (∫ a, lo*g+B a ∂ν) ≤ (∫ a, X a + E a + (1/r)*D a^2 ∂ν) at hmean
  have hXE : Integrable (fun a => X a + E a) ν := hiX.add hiE
  rw [integral_add (integrable_const _) hiB,integral_const,probReal_univ,one_smul,
    integral_add hXE (hiD.const_mul _),integral_add hiX hiE,integral_const_mul] at hmean
  have hB0 : (∫ a, B a ∂ν) = 0 := hB
  rw [hB0,add_zero] at hmean
  have hX : (∫ a,X a ∂ν) = 200*((∫ a, H a ∂ν)-C) + (lo/8)*(∫ a,G a ∂ν) := by
    unfold X
    rw [integral_add (f:=fun a => 200*(H a-C)) ((hiH.sub (integrable_const C)).const_mul 200)
      (hiG.const_mul _),integral_const_mul,integral_const_mul,integral_sub hiH (integrable_const _)]
    simp [G]
  have hE : (∫ a,E a ∂ν) = (∫ a,U a^2 ∂ν)+(4/μ^2)*(∫ a,V a^2 ∂ν) := by
    unfold E
    rw [integral_add hiU (hiV.const_mul _),integral_const_mul]
  rw [hX,hE] at hmean
  have hS := P.totalFirstMoment_nonnegative
  have hS' := hS.trans hSum
  have hup := mul_le_mul hSum (add_le_add le_rfl hSum) (by positivity : 0 ≤ 1+P.totalFirstMoment) hS'
  have hM : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hG' : (∫ a, G a ∂ν) ≤ 2*g+A*S*(1+S)/(m:ℝ) := by
    apply hG.trans
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hM.le
    simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_left hup hA.le
  have hD' : (∫ a,D a^2 ∂ν) ≤ 9/(m:ℝ) := hD
  have hU' : (∫ a,U a^2 ∂ν) ≤ S/(m:ℝ) := hU.trans (div_le_div_of_nonneg_right hSum hM.le)
  have hV' : (∫ a,V a^2 ∂ν) ≤ 1/(m:ℝ) := hV
  have hg : 0 ≤ g := sub_nonneg.mpr (P.intervalScalarRatio_bounds hP hlo hlh).1
  have hcost := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hG' (show 0 ≤ lo/8 by positivity)) hU')
      (add_le_add (mul_le_mul_of_nonneg_left hV' (show 0 ≤ 4/μ^2 by positivity))
        (mul_le_mul_of_nonneg_left hD' (show 0 ≤ 1/r by positivity)))
  let L := (lo/8)*A*S*(1+S)+S+4/μ^2+9/r
  have hLc : 0 ≤ L/(m:ℝ) := by unfold L; positivity
  change lo/400*g-L/(m:ℝ) ≤ (∫ a, H a ∂ν)-C
  have hx : lo*g ≤ 200*((∫ a,H a ∂ν)-C) + (lo/8)*(2*g) + L/(m:ℝ) := by
    unfold L
    rw [add_div,add_div,add_div]
    have hcost' := hcost
    simp only [div_eq_mul_inv] at hcost' hmean ⊢
    nlinarith only [hmean,hcost']
  nlinarith only [hx,hLc,mul_nonneg hlo.le hg]

end ProphetSecretary.FixedHorizon
