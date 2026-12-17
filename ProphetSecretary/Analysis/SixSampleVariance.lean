import ProphetSecretary.Analysis.SixSampleMoments

/-! # Variance of the six-sample multilevel estimator -/

open MeasureTheory ProbabilityTheory

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

lemma variance_sixSample_step (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State)
    (hx : D.isEmpty x=false) :
    variance (fun t => sixSampleEstimate D (r+2) x t) (sixSampleTreeLaw μ (r+2))=
      variance (fun t => sixSampleEstimate D (r+1) x t) (sixSampleTreeLaw μ (r+1))/6+
        variance (sixSampleCorrection D r x)
          (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r)))/96 := by
  letI : IsProbabilityMeasure (sixSampleTreeLaw μ r) := sixSampleTreeLaw_probability μ r
  letI : IsProbabilityMeasure (sixSampleTreeLaw μ (r+1)) := sixSampleTreeLaw_probability μ (r+1)
  let f : SixSampleTree Seed (r+1) → ℝ := fun t => sixSampleEstimate D (r+1) x t
  let g := sixSampleCorrection D r x
  let ν := Measure.pi fun _ : Fin 6 => sixSampleTreeLaw μ (r+1)
  let ξ := Measure.pi fun _ : Fin 6 => μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))
  have hf := memLp_sixSampleEstimate D hD hEmpty hOffset hPay μ (r+1) x
  have hg := memLp_sixSampleCorrection D hD hPay μ r x
  have hm : Measurable (fun t : SixSampleTree Seed (r+2) => sixSampleEstimate D (r+2) x t) :=
    (measurable_sixSampleEstimate D hD (r+2)).comp (measurable_const.prodMk measurable_id)
  have ht := ((sixSampleStep_measurePreserving μ r).symm (sixSampleStepMeasurableEquiv Seed r)).variance_fun_comp hm.aemeasurable
  rw [← ht]
  change variance (fun d : SixSampleStepData Seed r =>
    sixSampleEstimate D (r+2) x ((sixSampleStepMeasurableEquiv Seed r).symm d)) (ν.prod ξ)=_
  simp_rw [sixSampleStep_formula D r x hx]
  exact variance_independent_six_averages (sixSampleTreeLaw μ (r+1))
    (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) hf hg

lemma variance_sixSample_one_le (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (x : State) (hx : D.isEmpty x=false) :
    variance (fun t => sixSampleEstimate D 1 x t) (sixSampleTreeLaw μ 1)≤1/96 := by
  let f := fun s : Seed => sixSamplePayoff D 0 x (s,SixSampleTree.zero)
  have hm : Measurable f := (measurable_sixSamplePayoff D hD 0 x).comp (measurable_id.prodMk measurable_const)
  have hB (s : Seed) : |f s|≤1 := by
    change |D.payoff x (D.sample x s)
      (if D.isEmpty (D.child x (D.sample x s)) then D.emptyValue (D.child x (D.sample x s))
        else D.offset (D.child x (D.sample x s)))|≤1
    have h := hPay x (D.sample x s)
      (if D.isEmpty (D.child x (D.sample x s)) then D.emptyValue (D.child x (D.sample x s))
        else D.offset (D.child x (D.sample x s)))
    exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩
  have hf : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ (fun s => by simpa only [Real.norm_eq_abs] using hB s))
  have hA : AEStronglyMeasurable (fun t : SixSampleTree Seed 1 => sixSampleEstimate D 1 x t) (sixSampleTreeLaw μ 1) :=
    ((measurable_sixSampleEstimate D hD 1).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have ht := ((sixSampleOne_measurePreserving μ).symm (sixSampleOneMeasurableEquiv Seed)).variance_fun_comp hA.aemeasurable
  have he : (fun s : Fin 6 → Seed => sixSampleEstimate D 1 x ((sixSampleOneMeasurableEquiv Seed).symm s))=
      fun s => D.offset x+(1/4:ℝ)*sixAverage f s := by
    funext s
    rw [sixSampleOne_formula D x hx]
    rfl
  rw [←ht]
  change variance (fun s : Fin 6 → Seed => sixSampleEstimate D 1 x ((sixSampleOneMeasurableEquiv Seed).symm s))
    (Measure.pi fun _ : Fin 6 => μ)≤_
  rw [he,variance_const_add ((measurable_sixAverage hm).const_mul (1/4:ℝ)).aestronglyMeasurable,
    variance_const_mul,variance_sixAverage μ hf]
  have hV := variance_le_expectation_sq hf.aestronglyMeasurable
  have hSq : (∫ s, f s^2 ∂μ)≤1 := by
    calc
      _ ≤ ∫ _s : Seed, (1:ℝ) ∂μ := integral_mono hf.integrable_sq (integrable_const _) (fun s => by
        have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).2 (hB s)
        simpa only [sq_abs,one_pow] using h)
      _ = _ := by simp
  have hV' : variance f μ≤1 := hV.trans hSq
  linarith only [hV']

end ProphetSecretary.Analysis
