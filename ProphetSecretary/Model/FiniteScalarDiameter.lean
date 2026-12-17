import ProphetSecretary.Model.FiniteDurationResponse
import ProphetSecretary.Model.SmoothEnvelopeDuration

/-!
# A finite quadratic diameter bound

A midpoint optimizer has small gap when the endpoint gaps are small.
The finite duration response and the proved smooth-envelope comparison
then bound the distance of the two weights. Large gaps are covered by
the unit length of the weight interval. All constants precede the
finite instance; no limiting instance is used.
-/

open MeasureTheory Set
namespace ProphetSecretary.Model
open ProphetSecretary.Probability

/-- Paper label `updual:modulus`, uniformly on an interior weight interval. -/
theorem finite_quadratic_scalar_diameter (H S0 μ δ : ℝ)
    (hH : 0<H) (hS0 : 0≤S0) (hμ : 0<μ) (hδ : 0<δ) :
    ∃ K : ℝ,0<K ∧ ∀ (n : ℕ) (P : Instance n),
      (∀ i,∀ᵐ x ∂P.law i,x≤H) → P.totalFirstMoment≤S0 → μ≤P.expectedMaximum →
      ∀ a∈Icc δ (1-δ),∀ b∈Icc δ (1-δ),
        (b-a)^2≤K*(normalizedScalarGap P a+normalizedScalarGap P b) := by
  obtain ⟨d0,I0,b0,hd0,hI0,hb0,hResponse⟩ := finite_duration_response_nonzero H μ δ hH hμ hδ
  let D := smoothEnvelopeDurationConstant H S0 δ I0
  let K := max (1/d0) ((D/b0)^2)
  have hK : 0<K := (one_div_pos.mpr hd0).trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro n P hcap hS hMean a ha b hb
  have hP := P.integrable_maximum_of_bounded hcap
  have haU : a∈Icc (0:ℝ) 1 := ⟨hδ.le.trans ha.1,by linarith only [ha.2,hδ]⟩
  have hbU : b∈Icc (0:ℝ) 1 := ⟨hδ.le.trans hb.1,by linarith only [hb.2,hδ]⟩
  let s := normalizedScalarGap P a+normalizedScalarGap P b
  have hs : 0≤s := add_nonneg (normalizedScalarGap_nonnegative P hP haU) (normalizedScalarGap_nonnegative P hP hbU)
  have hWidth : (b-a)^2≤1 := by
    apply (sq_le_one_iff_abs_le_one _).mpr
    exact abs_le.mpr ⟨by linarith only [haU.2,hbU.1],by linarith only [haU.1,hbU.2]⟩
  change (b-a)^2≤K*s
  by_cases hLarge : d0≤s
  · have hKd : 1≤K*d0 := (div_le_iff₀ hd0).mp (le_max_left _ _)
    have hKs := mul_le_mul_of_nonneg_left hLarge hK.le
    exact hWidth.trans (hKd.trans hKs)
  · let w := (a+b)/2
    have hw : w∈Icc δ (1-δ) := by
      constructor <;> dsimp only [w] <;> linarith only [ha.1,ha.2,hb.1,hb.2]
    have hMid : normalizedScalarGap P w≤s := by
      have h := (normalizedScalarGap_convex P hP).2 haU hbU
        (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
      simp only [smul_eq_mul] at h
      rw [show (1/2:ℝ)*a+(1/2:ℝ)*b=w by dsimp only [w]; ring] at h
      change normalizedScalarGap P w≤_
      dsimp only [s] at hs ⊢
      nlinarith only [h,hs]
    obtain ⟨g,hg,hgb,hgm,hInfo,hDur⟩ := hResponse n P hcap w hw hMean (hMid.trans (not_le.mp hLarge).le)
    let π := P.valuePolicy (w := w) (c := 1-w) hP (hδ.le.trans hw.1) (by linarith only [hδ.le,hw.2])
    change b0≤π.expectedDurationScore P g at hDur
    have hBound := P.canonical_midpoint_durationScore_separation_bound hH.le hS0 hδ hI0.le
      hcap hS ha hb g hg (fun i => Filter.Eventually.of_forall (hgb i)) hgm hInfo
    change |b-a| * |π.expectedDurationScore P g|≤D*Real.sqrt s at hBound
    have hLow := mul_le_mul_of_nonneg_left (hDur.trans (le_abs_self _)) (abs_nonneg (b-a))
    have hSep : |b-a| * b0≤D*Real.sqrt s := hLow.trans hBound
    have hSq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (b-a)) hb0.le) hSep 2
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt hs] at hSq
    have hConst : D^2≤K*b0^2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hb0)).mp
      have hK2 : (D/b0)^2≤K := le_max_right _ _
      rw [div_pow] at hK2
      exact hK2
    have hScaled := mul_le_mul_of_nonneg_right hConst hs
    have hFinal : (b-a)^2*b0^2≤(K*s)*b0^2 := by nlinarith only [hSq,hScaled]
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hb0)).mp hFinal

end ProphetSecretary.Model
