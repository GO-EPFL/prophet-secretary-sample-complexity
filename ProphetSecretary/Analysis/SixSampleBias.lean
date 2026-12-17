import ProphetSecretary.Analysis.SixSampleMoments

/-! # Expectation telescoping for the six-sample recursion -/

open MeasureTheory
open scoped BigOperators

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

lemma integral_sixSample_one (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (x : State) (hx : D.isEmpty x=false) :
    (∫ t, sixSampleEstimate D 1 x t ∂sixSampleTreeLaw μ 1)=D.offset x+
      (1/4)*∫ q, sixSamplePayoff D 0 x q ∂μ.prod (sixSampleTreeLaw μ 0) := by
  let f := fun s => D.payoff x (D.sample x s)
    (if D.isEmpty (D.child x (D.sample x s)) then D.emptyValue (D.child x (D.sample x s))
      else D.offset (D.child x (D.sample x s)))
  have hm : Measurable f := by
    have he : (fun q : Seed => sixSamplePayoff D 0 x (q,SixSampleTree.zero))=f := rfl
    rw [←he]
    exact (measurable_sixSamplePayoff D hD 0 x).comp (measurable_id.prodMk measurable_const)
  have hBound (s : Seed) : |f s|≤1 := by
    dsimp only [f]
    have h := hPay x (D.sample x s)
      (if D.isEmpty (D.child x (D.sample x s)) then D.emptyValue (D.child x (D.sample x s))
        else D.offset (D.child x (D.sample x s)))
    exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩
  have hlp : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hBound)
  have hi : Integrable f μ := hlp.integrable (by norm_num)
  have he : (fun t : SixSampleTree Seed 1 => sixSampleEstimate D 1 x t)=
      fun t => D.offset x+(1/4)*sixAverage f (sixSampleOneMeasurableEquiv Seed t) := by
    funext t
    cases t with
    | one transition =>
      simp only [sixSampleEstimate,hx,Bool.false_eq_true,ite_false]
      change D.offset x+(1/24)*(∑ j : Fin 6,f (transition j))=_
      change D.offset x+(1/24)*(∑ j : Fin 6,f (transition j))=
        D.offset x+(1/4)*((1/6)*∑ j : Fin 6,f (transition j))
      ring
  have hAvg : Integrable (sixAverage f) (Measure.pi fun _ : Fin 6 => μ) :=
    (memLp_sixAverage μ hlp).integrable (by norm_num)
  have hPayInt := (memLp_sixSamplePayoff D hD hPay μ 0 x).integrable (by norm_num)
  have hPayEq : (∫ q, sixSamplePayoff D 0 x q ∂μ.prod (sixSampleTreeLaw μ 0))=∫ s, f s ∂μ := by
    rw [integral_prod _ hPayInt]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by
      dsimp only
      rw [sixSampleTreeLaw,integral_dirac]
      rfl)
  have hInt : Integrable (fun t : SixSampleTree Seed 1 => (1/4:ℝ)*sixAverage f (sixSampleOneMeasurableEquiv Seed t))
      (sixSampleTreeLaw μ 1) :=
    ((sixSampleOne_measurePreserving μ).integrable_comp_of_integrable hAvg).const_mul _
  have hAvgEq : (∫ t, sixAverage f (sixSampleOneMeasurableEquiv Seed t) ∂sixSampleTreeLaw μ 1)=
      ∫ t, sixAverage f t ∂Measure.pi (fun _ : Fin 6 => μ) :=
    (sixSampleOne_measurePreserving μ).hasLaw.integral_comp hAvg.aestronglyMeasurable
  rw [he,integral_add (integrable_const _) hInt,
    integral_const,probReal_univ,one_smul,integral_const_mul,
    hAvgEq,
    integral_sixAverage μ hi,hPayEq]

lemma integral_sixSample_expectation (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State) (hx : D.isEmpty x=false) :
    (∫ t, sixSampleEstimate D (r+1) x t ∂sixSampleTreeLaw μ (r+1))=D.offset x+
      (1/4)*∫ q, sixSamplePayoff D r x q ∂μ.prod (sixSampleTreeLaw μ r) := by
  induction r with
  | zero => exact integral_sixSample_one D hD hPay μ x hx
  | succ r ih =>
    rw [show r+1+1=r+2 from rfl,integral_sixSample_step D hD hEmpty hOffset hPay μ r x hx,ih]
    ring

end ProphetSecretary.Analysis
