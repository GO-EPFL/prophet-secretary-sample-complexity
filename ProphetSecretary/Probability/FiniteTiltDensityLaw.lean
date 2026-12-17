import ProphetSecretary.Probability.ProductTiltHellinger

/-!
# Product likelihood densities on finite coordinate types

The complete training array is indexed by identities and sample columns.
An explicit rectangle calculation identifies its product-tilt law with
the mean-one product density relative to the original array law.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace ProphetSecretary.Probability
variable {ι : Type*} [Fintype ι]

noncomputable def finiteTiltLaw (μ : ι → Measure ℝ) (h : ι → ℝ → ℝ) (t : ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun i => tiltLaw (μ i) (h i) t)

lemma finiteTiltLaw_eq_withDensity (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ι → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂μ i, |h i x| ≤ 1) (hm : ∀ i, ∫ x, h i x ∂μ i = 0)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    finiteTiltLaw μ h θ = (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (finiteTiltDensity h θ x)) := by
  haveI : ∀ i, IsProbabilityMeasure (tiltLaw (μ i) (h i) θ) := fun i => tiltLaw_probability (hh i) (hb i) (hm i) hθ
  change Measure.pi (fun i => tiltLaw (μ i) (h i) θ) = _
  apply Measure.pi_eq
  intro s hs
  have hrect := MeasurableSet.univ_pi hs
  have he (x : ι → ℝ) : (univ.pi s).indicator (finiteTiltDensity h θ) x =
      ∏ i, (s i).indicator (tiltFactor (h i) θ) (x i) := by
    by_cases hx : x ∈ univ.pi s
    · have hx' : ∀ i, x i ∈ s i := fun i => hx i (Set.mem_univ i)
      simp only [Set.indicator_of_mem hx, finiteTiltDensity]
      apply Finset.prod_congr rfl
      intro i _
      rw [Set.indicator_of_mem (hx' i)]
    · have hx' : ∃ i, x i ∉ s i := by simpa only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] using hx
      obtain ⟨i, hi⟩ := hx'
      rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Set.indicator_of_notMem hi _
  have h0i (i : ι) : 0 ≤ ∫ x, (s i).indicator (tiltFactor (h i) θ) x ∂μ i := by
    apply integral_nonneg_of_ae
    exact (tiltFactor_ae_nonnegative (hb i) hθ).mono fun x hx => by
      unfold Set.indicator
      split_ifs <;> simp_all
  rw [withDensity_apply _ hrect]
  rw [← ofReal_integral_eq_lintegral_ofReal (finiteTiltDensity_integrable μ h hh hb θ).integrableOn
    (ae_restrict_of_ae (finiteTiltDensity_nonnegative_ae μ h hb hθ))]
  rw [← integral_indicator hrect]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ => h0i i)]
  apply Finset.prod_congr rfl
  intro i _
  exact (tiltLaw_apply_eq_indicator (hh i) (hb i) hθ (s i) (hs i)).symm


end ProphetSecretary.Probability
