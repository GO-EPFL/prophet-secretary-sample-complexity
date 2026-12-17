import ProphetSecretary.FixedHorizon.RewardSelection
import ProphetSecretary.FixedHorizon.OfflineTarget

/-! # Combining the signed errors of the two independent training blocks -/
open MeasureTheory Set Filter
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
variable {Ω : Type} [MeasurableSpace Ω]

lemma combined_moments (D : Measure Ω) [IsProbabilityMeasure D]
    {e W : Ω → ℝ} {a b r : ℝ}
    (he : Integrable e D) (he2 : Integrable (fun x => e x^2) D)
    (hw : Integrable W D) (hw2 : Integrable (fun x => W x^2) D)
    (he₁ : (∫ x,e x ∂D) ≤ r) (he₂ : (∫ x,e x^2 ∂D) ≤ 2*r)
    (hw₁ : (∫ x,W x ∂D) ≤ a) (hw₂ : (∫ x,W x^2 ∂D) ≤ b) :
    Integrable (fun x => (e x+W x)^2) D ∧
    (∫ x,e x+W x ∂D) ≤ r+a ∧ (∫ x,(e x+W x)^2 ∂D) ≤ 4*r+2*b := by
  have h : Integrable (fun x => 2*(e x^2+W x^2)) D := (he2.add hw2).const_mul _
  have hp (x : Ω) : (e x+W x)^2 ≤ 2*(e x^2+W x^2) := by nlinarith only [sq_nonneg (e x-W x)]
  have hi : Integrable (fun x => (e x+W x)^2) D := by
    apply h.mono' ((he.aestronglyMeasurable.add hw.aestronglyMeasurable).pow 2)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hp x
  refine ⟨hi,by rw [integral_add he hw]; exact add_le_add he₁ hw₁,?_⟩
  apply (integral_mono hi h hp).trans
  rw [integral_const_mul,integral_add he2 hw2]
  linarith only [he₂,hw₂]

lemma combine_regret (D : Measure Ω) [IsProbabilityMeasure D]
    {r r₀ B : Ω → ℝ} {a b u : ℝ}
    (hr : Integrable r D) (hr₀ : Integrable r₀ D) (hB : Integrable B D)
    (hrm : (∫ x,r₀ x ∂D) ≤ a+b) (hBm : (∫ x,B x ∂D) ≤ 2*u)
    (hp : ∀ᵐ x ∂D, r x ≤ r₀ x+18*u+2*B x) :
    (∫ x,r x ∂D) ≤ a+b+22*u := by
  have h1 : Integrable (fun x => r₀ x+18*u) D := hr₀.add (integrable_const _)
  have h := integral_mono_ae hr (h1.add (hB.const_mul 2)) hp
  rw [integral_add' h1 (hB.const_mul 2),integral_add hr₀ (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at h
  linarith only [h,hrm,hBm]

lemma reward_average (D : Measure Ω) [IsProbabilityMeasure D]
    {F r Z e W R : Ω → ℝ} {μ K z₀ cM m KR KE KQ : ℝ}
    (hμ : 0 < μ) (hK : 0 < K) (hm : 0 < m) (hz₀ : z₀ ∈ Icc (0:ℝ) (1/4))
    (hKE : 0 ≤ KE) (hF : Integrable F D) (hr : Integrable r D)
    (hZ : Measurable Z) (hz : ∀ x, Z x ∈ Icc (0:ℝ) (1/4))
    (he : Integrable e D) (he2 : Integrable (fun x => e x^2) D)
    (hw : Integrable W D) (hw2 : Integrable (fun x => W x^2) D) (hR : Integrable R D)
    (hDistance : ∀ x,(Z x-z₀)^2 ≤ K*F x)
    (hRegret : (∫ x,r x ∂D) ≤ KR)
    (he₁ : (∫ x,e x ∂D) ≤ 1/m) (he₂ : (∫ x,e x^2 ∂D) ≤ 2/m)
    (hw₁ : (∫ x,W x ∂D) ≤ KE/m) (hw₂ : (∫ x,W x^2 ∂D) ≤ KQ/m)
    (hMaster : ∀ᵐ x ∂D,(μ/2)*F x-r x-Z x*(e x+W x) ≤ R x-cM) :
    cM+(μ/4)*(∫ x,F x ∂D)-KR-((1+KE)/4+K*(4+2*KQ)/μ)/m ≤ ∫ x,R x ∂D := by
  have he₂' : (∫ x,e x^2 ∂D) ≤ 2*(1/m) := he₂.trans_eq (by ring)
  obtain ⟨hi,ha,hb⟩ := combined_moments D he he2 hw hw2 he₁ he₂' hw₁ hw₂
  have hzI : Integrable (fun x => Z x*(e x+W x)) D :=
    (he.add hw).bdd_mul hZ.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hz x).1]
      exact (hz x).2)
  have h := discrete_expected_reward_from_moments D (e:=fun x => e x+W x)
    hμ hK hm hz₀.1 hz₀.2 (show 0 ≤ 1+KE by positivity) hF hr (he.add hw) hi hzI hR
    (Eventually.of_forall hDistance)
    (hRegret.trans_eq (mul_div_cancel_right₀ KR hm.ne').symm)
    (ha.trans_eq (by ring))
    (hb.trans_eq (by ring : 4*(1/m)+2*(KQ/m)=(4+2*KQ)/m)) hMaster
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

end ProphetSecretary.FixedHorizon
