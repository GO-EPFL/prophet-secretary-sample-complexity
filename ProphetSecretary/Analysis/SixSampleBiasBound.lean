import ProphetSecretary.Analysis.SixSampleBias
import ProphetSecretary.Analysis.SixSampleError

/-! # Squared bias of the six-sample estimator -/

open MeasureTheory

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

lemma sixSample_sq_bias_le (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (hLip : ∀ x y, LipschitzWith 1 (D.payoff x y))
    (v : State → ℝ) (hv : Measurable v) (hvb : ∀ x, |v x|≤5)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (E : ℝ)
    (hE : ∀ y, (∫ t, (sixSampleEstimate D r y t-v y)^2 ∂sixSampleTreeLaw μ r)≤E)
    (x : State) (hx : D.isEmpty x=false)
    (hfix : v x=D.offset x+(1/4)*∫ s, D.payoff x (D.sample x s) (v (D.child x (D.sample x s))) ∂μ) :
    ((∫ t, sixSampleEstimate D (r+1) x t ∂sixSampleTreeLaw μ (r+1))-v x)^2≤E/16 := by
  let ν := μ.prod (sixSampleTreeLaw μ r)
  let f := sixSamplePayoff D r x
  let g := fun q : Seed × SixSampleTree Seed r => D.payoff x (D.sample x q.1) (v (D.child x (D.sample x q.1)))
  have hgM : Measurable g := by
    have hs : Measurable (fun q : Seed × SixSampleTree Seed r => D.sample x q.1) :=
      hD.sample.comp (measurable_const.prodMk measurable_fst)
    have hc : Measurable (fun q : Seed × SixSampleTree Seed r => D.child x (D.sample x q.1)) :=
      hD.child.comp (measurable_const.prodMk hs)
    exact hD.payoff.comp ((measurable_const.prodMk hs).prodMk (hv.comp hc))
  have hgBound (q : Seed × SixSampleTree Seed r) : ‖g q‖≤1 := by
    rw [Real.norm_eq_abs]
    have h := hPay x (D.sample x q.1) (v (D.child x (D.sample x q.1)))
    change |D.payoff x (D.sample x q.1) (v (D.child x (D.sample x q.1)))|≤1
    exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩
  have hg : MemLp g 2 ν := MemLp.of_bound hgM.aestronglyMeasurable 1 (ae_of_all _ hgBound)
  have hf : MemLp f 2 ν := memLp_sixSamplePayoff D hD hPay μ r x
  have hgi := hg.integrable (by norm_num)
  have hfi := hf.integrable (by norm_num)
  have hi := integrable_sixSampleChildError D hD hEmpty hOffset hPay v hv hvb μ r x
  have hp (q : Seed × SixSampleTree Seed r) : (f q-g q)^2≤sixSampleChildError D v r x q := by
    have h := (hLip x (D.sample x q.1)).dist_le_mul
      (sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2) (v (D.child x (D.sample x q.1)))
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
    have hh := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h
    simpa only [f,g,sixSamplePayoff,sixSampleChildError,sq_abs] using hh
  have hiBound : (∫ q, (f q-g q)^2 ∂ν)≤E :=
    (integral_mono (hf.sub hg).integrable_sq hi hp).trans
      (integral_sixSampleChildError_le D hD hEmpty hOffset hPay v hv hvb μ r E hE x)
  have hJ := integral_square_sub_le ν (hf.sub hg) 0
  simp only [sub_zero] at hJ
  have hInt : (∫ q, (f-g) q ∂ν)=(∫ q, f q ∂ν)-(∫ q, g q ∂ν) := integral_sub hfi hgi
  have hgEq : (∫ q, g q ∂ν)=∫ s, D.payoff x (D.sample x s) (v (D.child x (D.sample x s))) ∂μ := by
    change (∫ q : Seed × SixSampleTree Seed r,
      D.payoff x (D.sample x q.1) (v (D.child x (D.sample x q.1))) ∂μ.prod (sixSampleTreeLaw μ r))=_
    exact (integral_fun_fst (μ := μ) (ν := sixSampleTreeLaw μ r)
      (fun s => D.payoff x (D.sample x s) (v (D.child x (D.sample x s))))).trans (by simp)

  rw [integral_sixSample_expectation D hD hEmpty hOffset hPay μ r x hx,hfix]
  change (D.offset x+(1/4)*(∫ q, f q ∂ν)-(D.offset x+(1/4)*_))^2≤E/16
  rw [← hgEq]
  have he : (D.offset x+(1/4)*(∫ q, f q ∂ν)-(D.offset x+(1/4)*(∫ q, g q ∂ν)))^2=
      (∫ q, (f-g) q ∂ν)^2/16 := by rw [hInt]; ring
  rw [he]
  exact div_le_div_of_nonneg_right (hJ.trans hiBound) (by norm_num)

end ProphetSecretary.Analysis
