import ProphetSecretary.FixedHorizon.RoundedGain
import ProphetSecretary.FixedHorizon.TargetUniform
import ProphetSecretary.Statistics.DiscreteRewardExpectation
import ProphetSecretary.Model.FrozenSelectedGapIntegrability

/-! # Why the selected coefficient has small gap with positive probability -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

lemma coefficientGap_integrable (P : Instance n) (hc : ∀ i,∀ᵐ x ∂P.law i, x ≤ 1)
    (D : Measure Ω) [IsProbabilityMeasure D] {lo : ℝ} (hlo : 0 < lo)
    {Z : Ω → ℝ} (hZ : Measurable Z) (hz : ∀ p, Z p ∈ Icc lo (1/4:ℝ)) :
    Integrable (fun p => scalarGap P 1 (Z p)) D := by
  have hP := P.integrable_maximum_of_bounded hc
  have hM := P.measurable_scalarValue_coefficients hP (W := fun _ => 1) measurable_const
    hZ (fun _ => zero_le_one) (fun x => hlo.le.trans (hz x).1)
  have hm : Measurable (fun p => scalarGap P 1 (Z p)) :=
    hM.sub (measurable_const.mul (measurable_const.add hZ))
  apply Integrable.of_bound hm.aestronglyMeasurable 2
  filter_upwards with p
  have hp := hlo.le.trans (hz p).1
  rw [Real.norm_eq_abs,abs_of_nonneg (scalarGap_nonnegative P hP zero_le_one hp)]
  unfold scalarGap
  have hb := mul_nonneg optimalCompetitiveRatio_nonnegative
    (add_nonneg (mul_nonneg zero_le_one P.expectedMaximum_nonnegative) hp)
  linarith only [hb,optimalScalarValue_le_benchmark P hP zero_le_one hp,
    P.expectedMaximum_le_of_bounded zero_le_one hc,(hz p).2]

lemma selection_pointwise {G G₀ g r Z z T C Y δ K : ℝ}
    (hK : 0 < K) (hbase : G₀ ≤ g)
    (hgap : G ≤ G₀ + r + (Z-z)*(T-C))
    (hrank : (Z-z)*(T-Y) ≤ δ) (hd : (Z-z)^2 ≤ K*(G₀+G)) :
    G ≤ 3*g + 2*r + 2*δ + K*(Y-C)^2 := by
  have h := discreteCoefficient_error_absorption (μ:=2) (e:=Y-C)
    (by norm_num) hK hd
  linarith only [h,hbase,hgap,hrank]

lemma selection_second {ρ g C W b shift e : ℝ}
    (hρ : ρ ≤ C+g+W) (hl : C-b ≤ ρ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (ρ-shift+e-C)^2 ≤ 8*(g^2+W^2+b+shift^2+e^2) := by
  have ha : (ρ-C)^2 ≤ 2*(g^2+W^2)+b := by
    rcases le_total C ρ with h|h
    · have hsq := pow_le_pow_left₀ (sub_nonneg.mpr h) (show ρ-C ≤ g+W by linarith) 2
      nlinarith only [hsq,sq_nonneg (g-W),hb]
    · have hsq := pow_le_pow_left₀ (sub_nonneg.mpr h) (show C-ρ ≤ b by linarith) 2
      nlinarith only [hsq,sq_nonneg g,sq_nonneg W,mul_le_of_le_one_left hb hb']
  nlinarith only [ha,sq_nonneg (ρ-C+shift-e),sq_nonneg (shift+e),sq_nonneg shift,
    sq_nonneg e,hb,sq_nonneg g,sq_nonneg W]

lemma selection_average (D : Measure Ω) [IsProbabilityMeasure D] {G r W B e : Ω → ℝ}
    {g K δ shift : ℝ} (_hK : 0 < K)
    (hG : Integrable G D) (hr : Integrable r D)
    (hW : Integrable (fun x => W x ^ 2) D) (hB : Integrable B D)
    (he : Integrable (fun x => e x ^ 2) D)
    (hp : ∀ᵐ x ∂D, G x ≤ 3*g + 2*r x + 2*δ +
       K*(8*(g^2 + W x^2 + B x + shift^2 + e x^2))) :
    (∫ x, G x ∂D) ≤ 3*g + 2*(∫ x,r x ∂D) + 2*δ +
      K*(8*(g^2 + (∫ x,W x^2 ∂D) + (∫ x,B x ∂D) + shift^2 + (∫ x,e x^2 ∂D))) := by
  have h1 : Integrable (fun x => 3*g + 2*r x) D := (integrable_const _).add (hr.const_mul _)
  have h2 : Integrable (fun x => g^2 + W x^2) D := (integrable_const _).add hW
  have h3 : Integrable (fun x => g^2 + W x^2 + B x) D := h2.add hB
  have h4 : Integrable (fun x => g^2 + W x^2 + B x + shift^2) D := h3.add (integrable_const _)
  have h5 : Integrable (fun x => g^2 + W x^2 + B x + shift^2 + e x^2) D := h4.add he
  have h6 : Integrable (fun x => 3*g + 2*r x + 2*δ) D := h1.add (integrable_const _)
  have hu := integral_mono_ae hG (h6.add ((h5.const_mul 8).const_mul K)) hp
  refine hu.trans_eq ?_
  rw [integral_add' h6 ((h5.const_mul 8).const_mul K)]
  simp only [integral_const_mul]
  rw [integral_add h1 (integrable_const _),integral_add (integrable_const _) (hr.const_mul _),
    integral_add h4 he,integral_add h3 (integrable_const _),integral_add h2 hB,
    integral_add (integrable_const _) hW,integral_const_mul]
  simp [integral_const_mul]

theorem selection_probability {Seed : Type} [MeasurableSpace Seed] (P : Instance n)
    (hc : ∀ i,∀ᵐ x ∂P.law i, x ≤ 1) (D : Measure (Reservoir n m × Seed))
    [IsProbabilityMeasure D] {lo κ d : ℝ} (hlo : 0 < lo) (hκ : 0 < κ) (hd : 0 < d)
    {Z : Reservoir n m × Seed → ℝ} (hZ : Measurable Z) (hz : ∀ p, Z p ∈ Icc lo (1/4:ℝ))
    (havg : (∫ x, scalarGap P 1 (Z x) ∂D) ≤ κ*d^2/2) :
    1/2 ≤ D.real (acceptedGap P Z κ d) := by
  have hP := P.integrable_maximum_of_bounded hc
  have hA := acceptedGap_measurable P hP hZ (fun p => hlo.le.trans (hz p).1) κ d
  have hI := coefficientGap_integrable P hc D hlo hZ hz
  apply localization_probability (by positivity : 0 < κ*d^2) havg
  rw [← show D.real (acceptedGap P Z κ d)ᶜ = 1 - D.real (acceptedGap P Z κ d) by rw [measureReal_compl hA,probReal_univ],← smul_eq_mul,← integral_indicator_const _ hA.compl]
  apply integral_mono ((integrable_const _).indicator hA.compl) hI
  intro x
  by_cases hx : x ∈ (acceptedGap P Z κ d)ᶜ
  · rw [Set.indicator_of_mem hx]
    change ¬ scalarGap P 1 (Z x) ≤ κ*d^2 at hx
    exact (lt_of_not_ge hx).le
  · rw [Set.indicator_of_notMem hx]
    exact scalarGap_nonnegative P hP zero_le_one (hlo.le.trans (hz x).1)

end ProphetSecretary.FixedHorizon
