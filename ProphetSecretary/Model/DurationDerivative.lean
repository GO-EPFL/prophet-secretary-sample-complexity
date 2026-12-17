import ProphetSecretary.Model.DurationCoefficientValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Increment bounds for the duration derivative

The scalar comparison uses the same interval of normalized coefficients
for the two fixed optimal policies. The resulting local slope bound tends
to the reciprocal of the base duration coefficient.
-/
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace ProphetSecretary.Model
variable {n : ℕ}

private lemma durationCoefficientRange {w c d : ℝ} (hw : 0<w) (hc : 0<c) (hcd : c≤d) :
    0<w/(w+d) ∧ w/(w+c)<1 ∧ w/(w+d)≤w/(w+c) := by
  have hs : 0<w+c := add_pos hw hc
  have hs' : 0<w+d := add_pos hw (hc.trans_le hcd)
  exact ⟨div_pos hw hs',(div_lt_one hs).mpr (by linarith only [hc]),
    div_le_div_of_nonneg_left hw.le hs (by linarith only [hcd])⟩

/-- Explicit derivative increment estimate before taking the local limit. -/
theorem Instance.durationCoefficient_derivative_increment (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c d : ℝ}
    (hw : 0<w) (hc : 0<c) (hcd : c<d) :
    0≤deriv (fun z => optimalScalarValue P w z) d-deriv (fun z => optimalScalarValue P w z) c ∧
    deriv (fun z => optimalScalarValue P w z) d-deriv (fun z => optimalScalarValue P w z) c≤
      (((w+d)/(w+c))+1)*(d-c)/(2*c) := by
  have hd : 0<d := hc.trans hcd
  let π := P.valuePolicy hP hw.le hc.le
  let ρ := P.valuePolicy hP hw.le hd.le
  let a := w/(w+d)
  let b := w/(w+c)
  have hs : 0<w+c := add_pos hw hc
  have hs' : 0<w+d := add_pos hw hd
  have hoptπ : π.scalarObjective P w c=optimalScalarValue P w c := P.valuePolicy_optimal hP hw hc.le
  have hoptρ : ρ.scalarObjective P w d=optimalScalarValue P w d := P.valuePolicy_optimal hP hw hd.le
  obtain ⟨ha,hb,hab⟩ := durationCoefficientRange hw hc hcd.le
  have hπ := π.durationRegret_normalized_bound P hP hw hc hd hoptπ ha hb (a := a) (b := b)
    ⟨hab,le_rfl⟩ ⟨le_rfl,hab⟩
  have hρ := ρ.durationRegret_normalized_bound P hP hw hd hc hoptρ ha hb (a := a) (b := b)
    ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
  have heπ : (w+d)*(1/(a^2*(1-b)))*(w/(w+d)-w/(w+c))^2/2=
      ((w+d)/(w+c))*(d-c)^2/(2*c) := by
    dsimp only [a,b]
    have he : 1-w/(w+c)=c/(w+c) := by field_simp; ring
    rw [he]
    field_simp [hw.ne',hc.ne',hs.ne',hs'.ne']
    ring
  have heρ : (w+c)*(1/(a^2*(1-b)))*(w/(w+c)-w/(w+d))^2/2=
      (d-c)^2/(2*c) := by
    dsimp only [a,b]
    have he : 1-w/(w+c)=c/(w+c) := by field_simp; ring
    rw [he]
    field_simp [hw.ne',hc.ne',hs.ne',hs'.ne']
    ring
  rw [heπ] at hπ
  rw [heρ] at hρ
  have hCompπ := scalarObjective_le_optimal π P hP hw.le hd.le
  have hCompρ := scalarObjective_le_optimal ρ P hP hw.le hc.le
  have hE : (d-c)*(ρ.expectedDuration P-π.expectedDuration P)=
      (optimalScalarValue P w d-π.scalarObjective P w d)+
      (optimalScalarValue P w c-ρ.scalarObjective P w c) := by
    rw [← hoptπ,← hoptρ,π.scalarObjective_eq P hP,π.scalarObjective_eq P hP,
      ρ.scalarObjective_eq P hP,ρ.scalarObjective_eq P hP]
    ring
  rw [P.durationCoefficient_deriv_eq hP hw hd,P.durationCoefficient_deriv_eq hP hw hc]
  change 0≤ρ.expectedDuration P-π.expectedDuration P ∧ _
  refine ⟨?_,?_⟩
  · exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hcd)).mp (hE.symm ▸
      add_nonneg (sub_nonneg.mpr hCompπ) (sub_nonneg.mpr hCompρ))
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr hcd)).mp
    rw [hE]
    have he : (d-c)*(((((w+d)/(w+c))+1)*(d-c))/(2*c))=
      ((w+d)/(w+c))*(d-c)^2/(2*c)+(d-c)^2/(2*c) := by ring
    rw [he]
    exact add_le_add hπ hρ

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.durationCoefficient_deriv_monotone (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w : ℝ} (hw : 0<w) :
    MonotoneOn (deriv (fun c => optimalScalarValue P w c)) (Ioi 0) := by
  intro c hc d _ hcd
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact le_rfl
  · exact sub_nonneg.mp (P.durationCoefficient_derivative_increment hP hw hc hlt).1

/-- At every point where the duration derivative is differentiable, its slope
is between zero and the reciprocal duration coefficient. -/
theorem Instance.durationCoefficient_secondDerivative_bounds (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0<c)
    (hD : DifferentiableAt ℝ (deriv (fun z => optimalScalarValue P w z)) c) :
    0≤deriv (deriv (fun z => optimalScalarValue P w z)) c ∧
    deriv (deriv (fun z => optimalScalarValue P w z)) c≤1/c := by
  let g := deriv (fun z => optimalScalarValue P w z)
  have hs : 0<w+c := add_pos hw hc
  have hL := hD.hasDerivAt.tendsto_slope_zero_right
  have hF : Tendsto (fun h : ℝ => (((w+(c+h))/(w+c))+1)/(2*c))
      (𝓝[>] 0) (𝓝 (1/c)) := by
    have h : Continuous (fun h : ℝ => (((w+(c+h))/(w+c))+1)/(2*c)) :=
      (((continuous_const.add (continuous_const.add continuous_id)).div_const
        (w+c)).add continuous_const).div_const (2*c)
    convert h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp only [add_zero,div_self hs.ne',one_add_one_eq_two]
    field_simp
  have hB : ∀ᶠ h : ℝ in 𝓝[>] 0,
      0≤h⁻¹*(g (c+h)-g c) ∧
      h⁻¹*(g (c+h)-g c)≤(((w+(c+h))/(w+c))+1)/(2*c) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0<h := hh
    obtain ⟨h0,h1⟩ := P.durationCoefficient_derivative_increment hP hw hc (by linarith : c<c+h)
    change 0≤g (c+h)-g c at h0
    change g (c+h)-g c≤_ at h1
    rw [add_sub_cancel_left] at h1
    refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) h0,?_⟩
    have he : h⁻¹*(g (c+h)-g c)=(g (c+h)-g c)/h := by ring
    rw [he]
    apply (div_le_iff₀ hpos).mpr
    simpa only [div_mul_eq_mul_div] using h1
  have hL' : Tendsto (fun h => h⁻¹*(g (c+h)-g c)) (𝓝[>] 0) (𝓝 (deriv g c)) := by
    simpa only [smul_eq_mul] using hL
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hL' (hB.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hL' hF (hB.mono fun _ h => h.2)⟩

/-- Duration-coordinate scalar curvature on all positive coefficients. -/
theorem Instance.durationCoefficient_curvature_ae (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w : ℝ} (hw : 0<w) :
    ∀ᵐ c ∂volume.restrict (Ioi (0:ℝ)),
      DifferentiableAt ℝ (deriv (fun z => optimalScalarValue P w z)) c ∧
      0≤deriv (deriv (fun z => optimalScalarValue P w z)) c ∧
      deriv (deriv (fun z => optimalScalarValue P w z)) c≤1/c := by
  filter_upwards [(P.durationCoefficient_deriv_monotone hP hw).ae_differentiableWithinAt
    measurableSet_Ioi,ae_restrict_mem measurableSet_Ioi] with c hD hc
  have hD' := hD.differentiableAt (isOpen_Ioi.mem_nhds hc)
  exact ⟨hD',P.durationCoefficient_secondDerivative_bounds hP hw hc hD'⟩

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

/-- An explicit local Lipschitz constant for the duration derivative. -/
theorem Instance.durationCoefficient_deriv_lipschitz (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w a b : ℝ}
    (hw : 0<w) (ha : 0<a) (hab : a≤b) :
    LipschitzOnWith (NNReal.mk ((((w+b)/(w+a))+1)/(2*a))
      (div_nonneg (add_nonneg (div_nonneg (add_nonneg hw.le (ha.le.trans hab))
        (add_nonneg hw.le ha.le)) zero_le_one) (by positivity)))
      (deriv (fun z => optimalScalarValue P w z)) (Icc a b) := by
  let g := deriv (fun z => optimalScalarValue P w z)
  let K := (((w+b)/(w+a))+1)/(2*a)
  have hM := P.durationCoefficient_deriv_monotone hP hw
  have hbound : ∀ c∈Icc a b,∀ d∈Icc a b,c≤d → g d-g c≤K*(d-c) := by
    intro c hc d hd hcd
    rcases eq_or_lt_of_le hcd with rfl | hcd
    · simp
    have hc0 : 0<c := ha.trans_le hc.1
    have hR : (w+d)/(w+c)≤(w+b)/(w+a) := by
      apply le_trans (div_le_div_of_nonneg_left (add_nonneg hw.le (hc0.le.trans hcd.le))
        (add_pos hw ha) (by linarith only [hc.1]))
      exact div_le_div_of_nonneg_right (by linarith only [hd.2]) (add_pos hw ha).le
    have hF : (((w+d)/(w+c))+1)/(2*c)≤K := by
      apply le_trans (div_le_div_of_nonneg_left
        (add_nonneg (div_nonneg (add_nonneg hw.le (hc0.le.trans hcd.le)) (add_pos hw hc0).le) zero_le_one)
        (by positivity : 0<2*a) (by linarith only [hc.1]))
      exact div_le_div_of_nonneg_right (by linarith only [hR]) (by positivity)
    have h := (P.durationCoefficient_derivative_increment hP hw hc0 hcd).2
    calc g d-g c≤((((w+d)/(w+c))+1)/(2*c))*(d-c) := by
          simpa only [div_mul_eq_mul_div] using h
         _≤K*(d-c) := mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr hcd.le)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro c hc d hd
  simp only [Real.dist_eq,NNReal.coe_mk]
  rcases le_total c d with hcd | hdc
  · rw [abs_sub_comm (g c),abs_of_nonneg (sub_nonneg.mpr (hM
      (ha.trans_le hc.1) (ha.trans_le hd.1) hcd)),abs_sub_comm c,
      abs_of_nonneg (sub_nonneg.mpr hcd)]
    exact hbound c hc d hd hcd
  · rw [abs_of_nonneg (sub_nonneg.mpr (hM (ha.trans_le hd.1) (ha.trans_le hc.1) hdc)),
      abs_of_nonneg (sub_nonneg.mpr hdc)]
    exact hbound d hd c hc hdc

/-- Local `C^{1,1}` regularity on the positive duration-coefficient axis. -/
theorem Instance.durationCoefficient_C11 (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w : ℝ} (hw : 0<w) :
    (∀ c∈Ioi (0:ℝ),DifferentiableAt ℝ (fun z => optimalScalarValue P w z) c) ∧
    ∀ a b : ℝ,0<a → a≤b → ∃ K : ℝ≥0,
      LipschitzOnWith K (deriv (fun z => optimalScalarValue P w z)) (Icc a b) := by
  refine ⟨fun c hc => (P.durationCoefficient_hasDerivAt hP hw hc).differentiableAt,?_⟩
  intro a b ha hab
  exact ⟨_,P.durationCoefficient_deriv_lipschitz hP hw ha hab⟩

end ProphetSecretary.Model
