import ProphetSecretary.Probability.LikelihoodRemainder

/-! # Score moments at the current product tilt

These are the current-information estimates in `eq:fixed-payoff-tilt`.
The optimizer, weights and bounded payoff remain fixed during differentiation.
-/
open MeasureTheory Set
open scoped BigOperators
namespace ProphetSecretary.Probability
variable {n : ℕ}

/-- The current score's second moment is its marginal information sum. -/
theorem productTilt_score_secondMoment (μ : Fin n → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i))
    (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1) (hm : ∀ i,(∫ x,h i x ∂μ i)=0)
    {θ : ℝ} (hθ : |θ|≤1/4) :
    (∫ x,(completeScore (fun i => tiltedScore (h i) θ) x)^2 ∂productTiltLaw μ h θ)=
      information (fun i => tiltLaw (μ i) (h i) θ) (fun i => tiltedScore (h i) θ) := by
  let ν := fun i => tiltLaw (μ i) (h i) θ
  haveI : ∀ i,IsProbabilityMeasure (ν i) := fun i => tiltLaw_probability (hh i) (hb i) (hm i) hθ
  exact completeScore_secondMoment_of_memLp ν (fun i => tiltedScore (h i) θ)
    (fun i => measurable_tiltedScore (hh i) θ)
    (fun i => tiltedScore_memLp_two (hh i) (hb i) (hm i) hθ)
    (fun i => tiltedScore_centered (hh i) (hb i) (hm i) hθ)

/-- Current information is at most four thirds of the base information. -/
theorem productTilt_information_le (μ : Fin n → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i))
    (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1) {θ : ℝ} (hθ : |θ|≤1/4) :
    information (fun i => tiltLaw (μ i) (h i) θ) (fun i => tiltedScore (h i) θ)≤(4/3)*information μ h := by
  unfold information
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => tiltedScore_secondMoment_le (hh i) (hb i) hθ

/-- The second logarithmic-likelihood core has L1 norm at most twice
its current information. -/
theorem secondLikelihoodCore_integrable_and_current_bound (μ : Fin n → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i))
    (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1) (hm : ∀ i,(∫ x,h i x ∂μ i)=0)
    {θ : ℝ} (hθ : |θ|≤1/4) :
    Integrable (secondLikelihoodCore h θ) (productTiltLaw μ h θ) ∧
      (∫ x,|secondLikelihoodCore h θ x| ∂productTiltLaw μ h θ)≤
        2*information (fun i => tiltLaw (μ i) (h i) θ) (fun i => tiltedScore (h i) θ) := by
  let ν : Fin n → Measure ℝ := fun i => tiltLaw (μ i) (h i) θ
  let s : Fin n → ℝ → ℝ := fun i => tiltedScore (h i) θ
  haveI : ∀ i, IsProbabilityMeasure (ν i) := fun i => tiltLaw_probability (hh i) (hb i) (hm i) hθ
  have hsM (i : Fin n) : Measurable (s i) := measurable_tiltedScore (hh i) θ
  have hsLp (i : Fin n) : MemLp (s i) 2 (ν i) := tiltedScore_memLp_two (hh i) (hb i) (hm i) hθ
  have hs0 (i : Fin n) : (∫ x, s i x ∂ν i) = 0 := tiltedScore_centered (hh i) (hb i) (hm i) hθ
  have hsBd (i : Fin n) : ∀ᵐ x ∂ν i, |s i x| ≤ 4 / 3 := by
    apply (tiltLaw_absolutelyContinuous (μ i) (h i) θ).ae_le
    exact (hb i).mono fun x hx => tiltedScore_abs_le hθ hx
  have hall : ∀ᵐ x ∂Measure.pi ν, ∀ i, |s i (x i)| ≤ 4 / 3 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hsBd i)
  have hScoreBd : ∀ᵐ x ∂Measure.pi ν, |completeScore s x| ≤ (4 / 3) * (n : ℝ) := by
    filter_upwards [hall] with x hx
    calc
      |completeScore s x| ≤ ∑ i, |s i (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (4 / 3 : ℝ) := Finset.sum_le_sum fun i _ => hx i
      _ = (4 / 3) * (n : ℝ) := by simp [nsmul_eq_mul, mul_comm]
  have hiScoreSq : Integrable (fun x : Fin n → ℝ => completeScore s x ^ 2) (Measure.pi ν) :=
    integrable_pow_of_bound (measurable_completeScore hsM) (by positivity) hScoreBd 2
  have hiSq (i : Fin n) : Integrable (fun x : Fin n → ℝ => s i (x i) ^ 2) (Measure.pi ν) :=
    ((hsLp i).comp_measurePreserving (measurePreserving_eval ν i)).integrable_sq
  have hiSumSq : Integrable (fun x : Fin n → ℝ => ∑ i, s i (x i) ^ 2) (Measure.pi ν) :=
    integrable_finsetSum _ (fun i _ => hiSq i)
  have hiCore : Integrable (fun x : Fin n → ℝ => |completeScore s x ^ 2 - ∑ i, s i (x i) ^ 2|) (Measure.pi ν) :=
    (hiScoreSq.sub hiSumSq).abs
  constructor
  · exact hiScoreSq.sub hiSumSq
  ·
    have hiAdd : Integrable (fun x : Fin n → ℝ => completeScore s x ^ 2 + ∑ i, s i (x i) ^ 2) (Measure.pi ν) :=
      hiScoreSq.add hiSumSq
    have hfirst := integral_mono hiCore hiAdd (fun x => by
      have hsq : 0 ≤ completeScore s x ^ 2 := sq_nonneg _
      have hsum : 0 ≤ ∑ i, s i (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    change (∫ x : Fin n → ℝ, |completeScore s x ^ 2 - ∑ i, s i (x i) ^ 2| ∂Measure.pi ν) ≤ _
    rw [integral_add hiScoreSq hiSumSq,
      completeScore_secondMoment_of_memLp ν s hsM hsLp hs0,
      integral_finsetSum _ (fun i _ => hiSq i)] at hfirst
    simp_rw [integral_coordinate_comp ν _ ((hsM _).pow_const 2) _] at hfirst
    change (∫ x : Fin n → ℝ, |completeScore s x ^ 2 - ∑ i, s i (x i) ^ 2| ∂Measure.pi ν) ≤ information ν s + information ν s at hfirst
    convert hfirst using 1
    dsimp only [ν,s]
    ring

/-- The fixed-payoff second derivative is bounded by twice its supremum
bound times the current score information. -/
theorem fixedPayoffSecond_abs_le_currentInformation (μ : Fin n → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i))
    (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1) (hm : ∀ i,(∫ x,h i x ∂μ i)=0)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) {B : ℝ} (hB : 0≤B)
    (hFb : ∀ᵐ x ∂Measure.pi μ,|F x|≤B) {θ : ℝ} (hθ : |θ|≤1/4) :
    |fixedPayoffSecond μ h F θ|≤
      2*B*information (fun i => tiltLaw (μ i) (h i) θ) (fun i => tiltedScore (h i) θ) := by
  let ν := productTiltLaw μ h θ
  have hAC : ν≪Measure.pi μ := by
    rw [show ν=(Measure.pi μ).withDensity (fun x => ENNReal.ofReal (likelihood h θ x)) from
      productTiltLaw_eq_withDensity μ h hh hb hm hθ]
    exact withDensity_absolutelyContinuous _ _
  have hFb' : ∀ᵐ x ∂ν,|F x|≤B := hAC.ae_le hFb
  have hC := secondLikelihoodCore_integrable_and_current_bound μ h hh hb hm hθ
  have hCm : Measurable (secondLikelihoodCore h θ) := by
    unfold secondLikelihoodCore
    exact ((measurable_completeScore fun i => measurable_tiltedScore (hh i) θ).pow_const 2).sub
      (Finset.measurable_sum _ (fun i _ => ((measurable_tiltedScore (hh i) θ).comp (measurable_pi_apply i)).pow_const 2))
  have hIF : Integrable (fun x => F x*secondLikelihoodCore h θ x) ν := by
    apply Integrable.mono' (hC.1.abs.const_mul B) (hF.mul hCm).aestronglyMeasurable
    filter_upwards [hFb'] with x hx
    simpa only [Real.norm_eq_abs,Pi.mul_apply,abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (secondLikelihoodCore h θ x))
  have he : fixedPayoffSecond μ h F θ=(∫ x,F x*secondLikelihoodCore h θ x ∂ν) := by
    rw [integral_productTiltLaw μ h hh hb hm hθ]
    unfold fixedPayoffSecond likelihoodSecond
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [he]
  calc
    _≤∫ x,|F x*secondLikelihoodCore h θ x| ∂ν := abs_integral_le_integral_abs
    _≤∫ x,B*|secondLikelihoodCore h θ x| ∂ν := by
      apply integral_mono_ae hIF.abs (hC.1.abs.const_mul B)
      filter_upwards [hFb'] with x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _=B*(∫ x,|secondLikelihoodCore h θ x| ∂ν) := integral_const_mul _ _
    _≤B*(2*information (fun i => tiltLaw (μ i) (h i) θ) (fun i => tiltedScore (h i) θ)) :=
      mul_le_mul_of_nonneg_left hC.2 hB
    _=_ := by ring

end ProphetSecretary.Probability
