import ProphetSecretary.Probability.ProductTiltAffinity

/-!
# Hellinger distance of opposite product tilts

The squared distance is twice the deficit of the product affinity.
The coordinate deficit bound has coefficient one, so the final bound
is `2 t²` times the total marginal score information.
-/

open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace ProphetSecretary.Probability
variable {ι : Type*} [Fintype ι]

noncomputable def productTiltHellingerSquared (μ : ι → Measure ℝ) (h : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x,(Real.sqrt (finiteTiltDensity h t x)-Real.sqrt (finiteTiltDensity h (-t) x))^2 ∂Measure.pi μ

lemma finiteTiltDensity_nonnegative_ae (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : ι → ℝ → ℝ) (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1) {t : ℝ} (ht : |t|≤1/4) :
    ∀ᵐ x ∂Measure.pi μ,0≤finiteTiltDensity h t x := by
  have hAll : ∀ᵐ x ∂Measure.pi μ,∀ i,|h i (x i)|≤1 := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hb i)
  filter_upwards [hAll] with x hx
  exact Finset.prod_nonneg (fun i _ => (by norm_num : (0:ℝ)≤3/4).trans (tiltFactor_bounds ht (hx i)).1)

lemma finiteTiltDensity_sqrt_pair_ae (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : ι → ℝ → ℝ) (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1) {t : ℝ} (ht : |t|≤1/4) :
    ∀ᵐ x ∂Measure.pi μ,
      Real.sqrt (finiteTiltDensity h t x)*Real.sqrt (finiteTiltDensity h (-t) x)=
        ∏ i,Real.sqrt (1-t^2*(h i (x i))^2) := by
  have hAll : ∀ᵐ x ∂Measure.pi μ,∀ i,|h i (x i)|≤1 := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hb i)
  have hNeg : |-t|≤1/4 := by simpa only [abs_neg] using ht
  filter_upwards [hAll] with x hx
  have hp (i : ι) : 0≤tiltFactor (h i) t (x i) :=
    (by norm_num : (0:ℝ)≤3/4).trans (tiltFactor_bounds ht (hx i)).1
  have hn (i : ι) : 0≤tiltFactor (h i) (-t) (x i) :=
    (by norm_num : (0:ℝ)≤3/4).trans (tiltFactor_bounds hNeg (hx i)).1
  unfold finiteTiltDensity
  rw [Real.sqrt_prod Finset.univ (fun i _ => hp i),Real.sqrt_prod Finset.univ (fun i _ => hn i),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.sqrt_mul (hp i)]
  congr 1
  unfold tiltFactor
  ring

/-- Exact affinity identity, valid for atomic marginals and empty products. -/
theorem productTiltHellingerSquared_eq (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : ι → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1)
    (hm : ∀ i,(∫ x,h i x ∂μ i)=0) {t : ℝ} (ht : |t|≤1/4) :
    productTiltHellingerSquared μ h t=2*(1-∏ i,tiltSquareRootAffinity (μ i) (h i) t) := by
  let F : (ι → ℝ) → ℝ := fun x => ∏ i,Real.sqrt (1-t^2*(h i (x i))^2)
  have hF : Integrable F (Measure.pi μ) :=
    Integrable.fintype_prod (fun i => integrable_affinityFactor (μ i) (h i) (hh i) t)
  have hp := finiteTiltDensity_integrable μ h hh hb t
  have hn := finiteTiltDensity_integrable μ h hh hb (-t)
  have hNeg : |-t|≤1/4 := by simpa only [abs_neg] using ht
  have hEq : (fun x => (Real.sqrt (finiteTiltDensity h t x)-Real.sqrt (finiteTiltDensity h (-t) x))^2)=ᵐ[Measure.pi μ]
      (fun x => finiteTiltDensity h t x+finiteTiltDensity h (-t) x-2*F x) := by
    filter_upwards [finiteTiltDensity_sqrt_pair_ae μ h hb ht,
      finiteTiltDensity_nonnegative_ae μ h hb ht,finiteTiltDensity_nonnegative_ae μ h hb hNeg] with x hpair hp hn
    have hpSq := Real.sq_sqrt hp
    have hnSq := Real.sq_sqrt hn
    change Real.sqrt (finiteTiltDensity h t x)*Real.sqrt (finiteTiltDensity h (-t) x)=F x at hpair
    nlinarith only [hpSq,hnSq,hpair]
  change (∫ x,(Real.sqrt (finiteTiltDensity h t x)-Real.sqrt (finiteTiltDensity h (-t) x))^2 ∂Measure.pi μ)=_
  rw [integral_congr_ae hEq]
  have hPlus : Integrable (fun x => finiteTiltDensity h t x+finiteTiltDensity h (-t) x) (Measure.pi μ) := hp.add hn
  rw [integral_sub hPlus (hF.const_mul 2),integral_add hp hn,integral_const_mul,
    integral_finiteTiltDensity μ h hh hb hm t,integral_finiteTiltDensity μ h hh hb hm (-t)]
  have hFM : (∫ x,F x ∂Measure.pi μ)=∏ i,tiltSquareRootAffinity (μ i) (h i) t :=
    integral_fintype_prod_eq_prod (μ := μ) (fun i x => Real.sqrt (1-t^2*(h i x)^2))
  rw [hFM]
  ring

/-- The complete independent array may be used here directly: each
repeated training coordinate contributes its own marginal score variance. -/
theorem productTiltHellingerSquared_le (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h : ι → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂μ i,|h i x|≤1)
    (hm : ∀ i,(∫ x,h i x ∂μ i)=0) {t : ℝ} (ht : |t|≤1/4) :
    productTiltHellingerSquared μ h t≤2*t^2*(∑ i,∫ x,(h i x)^2 ∂μ i) := by
  have hProd := ProphetSecretary.Analysis.product_difference_le_sum Finset.univ (fun _ : ι => (1:ℝ))
    (fun i => tiltSquareRootAffinity (μ i) (h i) t) (fun i => t^2*(∫ x,(h i x)^2 ∂μ i))
    (fun i => (tiltSquareRootAffinity_mem_unit (μ i) (h i) (hh i) t).1)
    (fun i => (tiltSquareRootAffinity_mem_unit (μ i) (h i) (hh i) t).2)
    (fun _ => le_rfl)
    (fun i => one_sub_tiltSquareRootAffinity_le (μ i) (h i) (hh i) (hb i) t)
  rw [Finset.prod_const_one,← Finset.mul_sum] at hProd
  rw [productTiltHellingerSquared_eq μ h hh hb hm ht]
  linarith only [hProd]

end ProphetSecretary.Probability
