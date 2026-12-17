import ProphetSecretary.FixedHorizon.SelectionBound
import ProphetSecretary.Statistics.DiscreteEndpointConstants

/-! # The reward and gap estimates for the numerical policy selected by rank -/
open MeasureTheory Set Filter
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

variable {n : ℕ}

lemma shifted_reward_point (P : Instance n) (π : RandomizedPolicy n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo μ z ρ e W shift : ℝ}
    (hlo : 0 < lo) (hμ : 0 < μ) (hμM : μ ≤ P.expectedMaximum)
    (hM : P.expectedMaximum ≤ 1/64) (hz : z ∈ Icc lo (1/4:ℝ))
    (hρ : ρ ≤ P.intervalScalarRatio lo (1/4) + W) (hs : 0 ≤ shift)
    (hleft : lo ≤ (μ/2)*normalizedScalarGap P (normalizedCoefficient lo))
    (hY : 0 ≤ ρ-shift+e)
    (hT : π.expectedDuration P ≤ ρ-shift+e ∨ z = lo) :
    (μ/2)*normalizedScalarGap P (normalizedCoefficient z) -
      (optimalScalarValue P 1 z - π.scalarObjective P 1 z) - z*(e+W) ≤
      π.expectedReward P - (optimalCompetitiveRatio*P.expectedMaximum+lo*shift) := by
  have hz0 := hlo.le.trans hz.1
  have h := P.intervalRatio_gap_absorption hP hlo hz (by linarith) hμM
  have he := π.reward_gap_duration_identity P hP hz0
  have hx := mul_le_mul_of_nonneg_right hz.1 hs
  have ht := mul_le_mul_of_nonneg_left hρ hz0
  unfold normalizedCoefficient at *
  rcases hT with hT|rfl
  · have h0 := normalizedScalarGap_nonnegative P hP (lam:=1/(1+z))
      ⟨by positivity,(div_le_one (by positivity : 0 < 1+z)).mpr (by linarith)⟩
    linarith only [h,he,hx,ht,mul_le_mul_of_nonneg_left hT hz0,mul_nonneg hμ.le h0]
  · have hT := mul_le_mul_of_nonneg_left ((π.expectedDuration_le_one P).trans
      (le_add_of_nonneg_left hY)) hlo.le
    linarith only [h,he,hleft,ht,hT]

lemma selected_gap_point (P : Instance n) (π : RandomizedPolicy n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo z z₀ ρ e W shift B K δ : ℝ}
    (hlo : 0 < lo) (hM : P.expectedMaximum ≤ 1/64)
    (hz₀ : z₀ ∈ Icc lo (1/4:ℝ)) (hmin : P.intervalScalarRatio lo (1/4) = P.durationScalarRatio z₀)
    (hK : 0 < K) (hd : (z-z₀)^2 ≤ K*(scalarGap P 1 z₀ + scalarGap P 1 z))
    (hρ : ρ ≤ P.intervalScalarRatio lo (1/4)+W)
    (hl : optimalCompetitiveRatio-B ≤ ρ) (hB : B ∈ Icc (0:ℝ) 1)
    (hrank : (z-z₀)*(π.expectedDuration P-(ρ-shift+e)) ≤ δ) :
    let g := P.intervalScalarRatio lo (1/4) - optimalCompetitiveRatio
    scalarGap P 1 z ≤ 3*g+2*(optimalScalarValue P 1 z-π.scalarObjective P 1 z)+2*δ+
      K*(8*(g^2+W^2+B+shift^2+e^2)) := by
  let g := P.intervalScalarRatio lo (1/4) - optimalCompetitiveRatio
  have hg : 0 ≤ g := sub_nonneg.mpr (P.intervalScalarRatio_bounds hP hlo (hz₀.1.trans hz₀.2)).1
  have hbase : scalarGap P 1 z₀ ≤ g := by
    rw [population_gap_eq P hlo hz₀ hmin]
    exact mul_le_of_le_one_right hg (by linarith only [hM,hz₀.2])
  have h := selection_pointwise hK hbase
    (gap_of_selected_policy P π hP (z:=z) (hlo.le.trans hz₀.1)) hrank hd
  have hu : ρ ≤ optimalCompetitiveRatio+g+W := by unfold g; linarith only [hρ]
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (selection_second hu hl hB.1 hB.2) hK.le))

variable {Ω : Type} [MeasurableSpace Ω]

theorem reach_average (D : Measure Ω) [IsProbabilityMeasure D]
    {ρ e T B gain q : Ω → ℝ} {p shift δ err : ℝ}
    (hρ : Integrable ρ D) (he : Integrable e D) (he2 : Integrable (fun x => e x^2) D)
    (ht : Integrable T D) (hb : Integrable B D) (hg : Integrable gain D) (hq : Integrable q D)
    (htime : ∀ᵐ x ∂D, ρ x-shift+e x-δ-8*e x^2 ≤ T x)
    (hreach : ∀ᵐ x ∂D, T x + p*gain x - err - 2*B x ≤ q x) :
    (∫ x,ρ x ∂D)-shift+(∫ x,e x ∂D)-δ-8*(∫ x,e x^2 ∂D) +
      p*(∫ x,gain x ∂D)-err-2*(∫ x,B x ∂D) ≤ ∫ x,q x ∂D := by
  have h1 : Integrable (fun x => ρ x-shift) D := hρ.sub (integrable_const _)
  have h2 : Integrable (fun x => ρ x-shift+e x) D := h1.add he
  have h3 : Integrable (fun x => ρ x-shift+e x-δ) D := h2.sub (integrable_const _)
  have h4 : Integrable (fun x => T x+p*gain x) D := ht.add (hg.const_mul _)
  have h5 : Integrable (fun x => T x+p*gain x-err) D := h4.sub (integrable_const _)
  have ha := integral_mono_ae (h3.sub (he2.const_mul _)) ht htime
  have hc := integral_mono_ae (h5.sub (hb.const_mul _)) hq hreach
  rw [integral_sub' h3 (he2.const_mul _),integral_sub h2 (integrable_const _),
    integral_add h1 he,integral_sub hρ (integrable_const _),integral_const_mul] at ha
  rw [integral_sub' h5 (hb.const_mul _),integral_sub h4 (integrable_const _),
    integral_add ht (hg.const_mul _),integral_const_mul,integral_const_mul] at hc
  simp only [integral_const,probReal_univ,one_smul] at ha hc
  linarith only [ha,hc]

end ProphetSecretary.FixedHorizon
