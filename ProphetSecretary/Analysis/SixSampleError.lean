import ProphetSecretary.Analysis.SixSampleMoments

/-! # Conditional child errors for the six-sample recursion -/

open MeasureTheory

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

noncomputable def sixSampleChildError (D : MultilevelRecursion State Seed Transition ℝ)
    (v : State → ℝ) (r : ℕ) (x : State) (q : Seed × SixSampleTree Seed r) : ℝ :=
  (sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2-v (D.child x (D.sample x q.1)))^2

lemma integrable_sixSampleChildError (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (v : State → ℝ) (hv : Measurable v) (hvb : ∀ x, |v x|≤5)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State) :
    Integrable (sixSampleChildError D v r x) (μ.prod (sixSampleTreeLaw μ r)) := by
  have hs : Measurable (fun q : Seed × SixSampleTree Seed r => D.sample x q.1) :=
    hD.sample.comp (measurable_const.prodMk measurable_fst)
  have hc : Measurable (fun q : Seed × SixSampleTree Seed r => D.child x (D.sample x q.1)) :=
    hD.child.comp (measurable_const.prodMk hs)
  have hm := (((measurable_sixSampleEstimate D hD r).comp (hc.prodMk measurable_snd)).sub (hv.comp hc)).pow_const 2
  apply Integrable.of_bound hm.aestronglyMeasurable ((9+(r:ℝ)/4)^2)
  apply ae_of_all
  intro q
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := abs_sub (sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2) (v (D.child x (D.sample x q.1)))
  have hh := sixSampleEstimate_abs_le D hEmpty hOffset hPay r (D.child x (D.sample x q.1)) q.2
  have hV := hvb (D.child x (D.sample x q.1))
  have hA : |sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2-v (D.child x (D.sample x q.1))|≤9+(r:ℝ)/4 := by
    linarith only [h,hh,hV]
  change (sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2-v (D.child x (D.sample x q.1)))^2≤_
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hA

lemma integral_sixSampleChildError_le (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (v : State → ℝ) (hv : Measurable v) (hvb : ∀ x, |v x|≤5)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (E : ℝ)
    (hE : ∀ y, (∫ t, (sixSampleEstimate D r y t-v y)^2 ∂sixSampleTreeLaw μ r)≤E) (x : State) :
    (∫ q, sixSampleChildError D v r x q ∂μ.prod (sixSampleTreeLaw μ r))≤E := by
  have hi := integrable_sixSampleChildError D hD hEmpty hOffset hPay v hv hvb μ r x
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ _s : Seed, E ∂μ := by
      apply integral_mono_ae hi.integral_prod_left (integrable_const E)
      exact ae_of_all _ (fun s => hE (D.child x (D.sample x s)))
    _ = _ := by simp

omit [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition] in
lemma sixSampleCorrection_sq_le (D : MultilevelRecursion State Seed Transition ℝ)
    (hLip : ∀ x y, LipschitzWith 1 (D.payoff x y)) (v : State → ℝ)
    (r : ℕ) (x : State) (q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r)) :
    (sixSampleCorrection D r x q)^2≤2*(sixSampleChildError D v (r+1) x (q.1,q.2.1)+
      sixSampleChildError D v r x (q.1,q.2.2)) := by
  let y := D.sample x q.1
  let child := D.child x y
  let a := sixSampleEstimate D (r+1) child q.2.1
  let b := sixSampleEstimate D r child q.2.2
  have h₁ : |D.payoff x y a-D.payoff x y (v child)|≤|a-v child| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (hLip x y).dist_le_mul a (v child)
  have h₂ : |D.payoff x y b-D.payoff x y (v child)|≤|b-v child| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (hLip x y).dist_le_mul b (v child)
  have hp₁ := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h₁
  have hp₂ := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h₂
  simp only [sq_abs] at hp₁ hp₂
  change (D.payoff x y a-D.payoff x y b)^2≤2*((a-v child)^2+(b-v child)^2)
  nlinarith [sq_nonneg (D.payoff x y a+D.payoff x y b-2*D.payoff x y (v child))]

end ProphetSecretary.Analysis
