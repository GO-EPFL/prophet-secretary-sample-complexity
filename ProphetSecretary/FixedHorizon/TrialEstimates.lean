import ProphetSecretary.FixedHorizon.MomentAssembly
import ProphetSecretary.FixedHorizon.ValidationOutcome

/-! # Integrated reward, localization and reach on the same selected index -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration Validation

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
noncomputable section

def gap (P : Instance n) (Z : Ω → ℝ) (x : Ω) := normalizedScalarGap P (normalizedCoefficient (Z x))
def loss (P : Instance n) (Z R T : Ω → ℝ) (x : Ω) :=
  optimalScalarValue P 1 (Z x) - R x - Z x*T x

omit [MeasurableSpace Ω] in
lemma loss_eq (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (Z R T : Ω → ℝ) (x : Ω) (π : RandomizedPolicy n)
    (hr : R x = π.expectedReward P) (ht : T x = π.expectedDuration P) :
    loss P Z R T x = optimalScalarValue P 1 (Z x) - π.scalarObjective P 1 (Z x) := by
  rw [loss,hr,ht,π.scalarObjective_eq _ hP]
  ring

lemma loss_integrable (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (D : Measure Ω) [IsProbabilityMeasure D] {Z R T : Ω → ℝ} {lo : ℝ}
    (hlo : 0 < lo) (hZ : Measurable Z) (hz : ∀ x, Z x ∈ Icc lo (1/4:ℝ))
    (hR : Integrable R D) (hT : Integrable T D) : Integrable (loss P Z R T) D := by
  have hz0 (x) := hlo.le.trans (hz x).1
  have hV : Integrable (fun x => optimalScalarValue P 1 (Z x)) D := by
    have hm := P.measurable_scalarValue_coefficients hP (W:=fun _ => 1) measurable_const
      hZ (fun _ => zero_le_one) hz0
    apply Integrable.of_bound hm.aestronglyMeasurable (P.expectedMaximum+1)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (optimalScalarValue_nonnegative P hP zero_le_one (hz0 x))]
    linarith only [optimalScalarValue_le_benchmark P hP zero_le_one (hz0 x),(hz x).2]
  have hzt : Integrable (fun x => Z x*T x) D :=
    hT.bdd_mul hZ.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hz0 x)]
      exact (hz x).2)
  exact (hV.sub hR).sub hzt

structure CalibrationData (P : Instance n) (D : Measure Ω)
    (Z R T ρ W B e : Ω → ℝ) (lo shift δ m A V H : ℝ) : Prop where
  selected : Measurable Z
  range : ∀ x, Z x ∈ Icc lo (1/4:ℝ)
  reward : Integrable R D
  duration : Integrable T D
  actual : ∀ x, ∃ π : RandomizedPolicy n, R x = π.expectedReward P ∧ T x = π.expectedDuration P
  target : TargetBounds D ρ W B (P.intervalScalarRatio lo (1/4)) (A/m) (V/m) H
  flag : ∀ x, B x ∈ Icc (0:ℝ) 1
  flagMean : (∫ x,B x ∂D) ≤ 2/m
  err : Integrable e D
  errSq : Integrable (fun x => e x^2) D
  bias : |∫ x,e x ∂D| ≤ 1/m
  variance : (∫ x,e x^2 ∂D) ≤ 2/m
  rank : ∀ z ∈ Icc lo (1/4:ℝ), ∀ᵐ x ∂D,
    0 ≤ ρ x-shift+e x ∧ ρ x-shift+e x-δ-8*e x^2 ≤ T x ∧
    (Z x-z)*(T x-(ρ x-shift+e x)) ≤ δ ∧ (T x ≤ ρ x-shift+e x ∨ Z x = lo)

variable {P : Instance n} {D : Measure Ω} [IsProbabilityMeasure D]
  {Z R T ρ W B e : Ω → ℝ} {lo shift δ m A V H : ℝ}

theorem CalibrationData.surplus (h : CalibrationData P D Z R T ρ W B e lo shift δ m A V H)
    (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1) {μ K z₀ r : ℝ}
    (hlo : 0 < lo) (hμ : 0 < μ) (hM : P.expectedMaximum ≤ 1/64) (hmin : μ ≤ P.expectedMaximum)
    (hs : 0 ≤ shift) (hm : 0 < m) (hA : 0 ≤ A) (hK : 0 < K)
    (hleft : lo ≤ μ/2*normalizedScalarGap P (normalizedCoefficient lo))
    (hz₀ : z₀ ∈ Icc lo (1/4:ℝ)) (hd : ∀ z ∈ Icc lo (1/4:ℝ),
      (z-z₀)^2 ≤ K*normalizedScalarGap P (normalizedCoefficient z))
    (hr : (∫ x,loss P Z R T x ∂D) ≤ r) :
    optimalCompetitiveRatio*P.expectedMaximum+lo*shift+
      (μ/4)*(∫ x,gap P Z x ∂D)-r-((1+A)/4+K*(4+2*V)/μ)/m ≤ ∫ x,R x ∂D := by
  have hP := P.integrable_maximum_of_bounded hc
  have hz (x) : Z x ∈ Icc (0:ℝ) (1/4) := ⟨hlo.le.trans (h.range x).1,(h.range x).2⟩
  have hf : Integrable (gap P Z) D := P.integrable_normalizedGap_of_weight hc D
    (W:=fun x => normalizedCoefficient (Z x)) (measurable_const.div (measurable_const.add h.selected))
    (fun x => ⟨(by norm_num : (0:ℝ) ≤ 4/5).trans (normalizedCoefficient_mem (hz x)).1,
      (normalizedCoefficient_mem (hz x)).2⟩)
  have hi := loss_integrable P hP D hlo h.selected h.range h.reward h.duration
  apply reward_average D hμ hK hm ⟨hlo.le.trans hz₀.1,hz₀.2⟩ hA hf hi h.selected hz
    h.err h.errSq h.target.signedInt h.target.squaredInt h.reward
    (fun x => hd _ (h.range x)) hr (abs_le.mp h.bias).2 h.variance h.target.mean h.target.square
  filter_upwards [h.rank _ hz₀] with x hx
  obtain ⟨π,hrx,htx⟩ := h.actual x
  rw [loss_eq P hP Z R T x π hrx htx,hrx]
  rw [htx] at hx
  exact shifted_reward_point P π hP hlo hμ hmin hM (h.range x) (h.target.signed x)
    hs hleft hx.1 hx.2.2.2

theorem CalibrationData.localize (h : CalibrationData P D Z R T ρ W B e lo shift δ m A V H)
    (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1) {K r : ℝ}
    (hlo : 0 < lo) (hl : lo ≤ 1/4) (hM : P.expectedMaximum ≤ 1/64)
    (hK : 0 < K) (hd : ∀ z ∈ Icc lo (1/4:ℝ), ∀ y ∈ Icc lo (1/4:ℝ),
      (y-z)^2 ≤ K*(scalarGap P 1 z + scalarGap P 1 y))
    (hr : (∫ x,loss P Z R T x ∂D) ≤ r) :
    let g := P.intervalScalarRatio lo (1/4) - optimalCompetitiveRatio
    (∫ x,scalarGap P 1 (Z x) ∂D) ≤
      3*g+2*r+2*δ+K*(8*(g^2+V/m+2/m+shift^2+2/m)) := by
  have hP := P.integrable_maximum_of_bounded hc
  obtain ⟨z,hz,hmin,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hl
  let g := P.intervalScalarRatio lo (1/4) - optimalCompetitiveRatio
  have hi := loss_integrable P hP D hlo h.selected h.range h.reward h.duration
  have hf := coefficientGap_integrable P hc D hlo h.selected h.range
  have hpt : ∀ᵐ x ∂D, scalarGap P 1 (Z x) ≤ 3*g + 2*loss P Z R T x + 2*δ +
       K*(8*(g^2 + W x^2 + B x + shift^2 + e x^2)) := by
    filter_upwards [h.rank _ hz] with x hx
    obtain ⟨π,hrx,htx⟩ := h.actual x
    rw [loss_eq P hP Z R T x π hrx htx]
    rw [htx] at hx
    exact selected_gap_point P π hP hlo hM hz hmin hK (hd _ hz _ (h.range x))
      (h.target.signed x) (h.target.above x) (h.flag x) hx.2.2.1
  have hbound := selection_average D hK hf hi h.target.squaredInt h.target.flagInt h.errSq hpt
  refine hbound.trans ?_
  have h1 := h.target.square
  have h2 := h.flagMean
  have h3 := h.variance
  gcongr

theorem CalibrationData.reach_bound (h : CalibrationData P D Z R T ρ W B e lo shift δ m A V H)
    {gain q : Ω → ℝ} {p : ℝ} (hl : lo ≤ 1/4)
    (hg : Integrable gain D) (hq : Integrable q D)
    (hreach : ∀ᵐ x ∂D, T x+p*gain x-18/m-2*B x ≤ q x) :
    H-shift-δ-39/m+p*(∫ x,gain x ∂D) ≤ ∫ x,q x ∂D := by
  have ht := (h.rank lo ⟨le_rfl,hl⟩).mono (fun _ h => h.2.1)
  have hu := reach_average D h.target.targetInt h.err h.errSq h.duration h.target.flagInt hg hq ht hreach
  have h1 := (abs_le.mp h.bias).1
  have h2 := h.target.lower
  have h3 := h.variance
  have h4 := h.flagMean
  simp only [div_eq_mul_inv] at hu h1 h3 h4 ⊢
  linarith only [hu,h1,h2,h3,h4]

end
end ProphetSecretary.FixedHorizon
