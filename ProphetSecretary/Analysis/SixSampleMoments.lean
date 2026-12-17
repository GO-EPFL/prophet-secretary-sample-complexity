import ProphetSecretary.Analysis.SixSampleMeasurable
import ProphetSecretary.Analysis.SixSampleAverage

/-!
# The expectation of the six-sample estimator

The negative adjacent-level term cancels the transition contribution of the
preceding-level average. Every integration uses the actual independent tree law.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

noncomputable def sixSamplePayoff (D : MultilevelRecursion State Seed Transition ℝ)
    (r : ℕ) (x : State) (q : Seed × SixSampleTree Seed r) : ℝ :=
  D.payoff x (D.sample x q.1) (sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2)

lemma measurable_sixSamplePayoff (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (r : ℕ) (x : State) : Measurable (sixSamplePayoff D r x) := by
  have hs : Measurable (fun q : Seed × SixSampleTree Seed r => D.sample x q.1) :=
    hD.sample.comp (measurable_const.prodMk measurable_fst)
  have hc : Measurable (fun q : Seed × SixSampleTree Seed r => D.child x (D.sample x q.1)) :=
    hD.child.comp (measurable_const.prodMk hs)
  exact hD.payoff.comp ((measurable_const.prodMk hs).prodMk
    ((measurable_sixSampleEstimate D hD r).comp (hc.prodMk measurable_snd)))

lemma memLp_sixSamplePayoff (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State) :
    MemLp (sixSamplePayoff D r x) 2 (μ.prod (sixSampleTreeLaw μ r)) :=
  MemLp.of_bound (measurable_sixSamplePayoff D hD r x).aestronglyMeasurable 1
    (ae_of_all _ (fun q => by
      rw [Real.norm_eq_abs]
      unfold sixSamplePayoff
      exact abs_le.mpr ⟨by linarith [(hPay x (D.sample x q.1)
        (sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2)).1],
        (hPay x (D.sample x q.1) (sixSampleEstimate D r (D.child x (D.sample x q.1)) q.2)).2⟩))

noncomputable def sixSampleCorrection (D : MultilevelRecursion State Seed Transition ℝ)
    (r : ℕ) (x : State) (q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r)) : ℝ :=
  sixSamplePayoff D (r+1) x (q.1,q.2.1)-sixSamplePayoff D r x (q.1,q.2.2)

lemma measurable_sixSampleCorrection (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (r : ℕ) (x : State) : Measurable (sixSampleCorrection D r x) :=
  ((measurable_sixSamplePayoff D hD (r+1) x).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
    ((measurable_sixSamplePayoff D hD r x).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

lemma memLp_sixSampleCorrection (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State) :
    MemLp (sixSampleCorrection D r x) 2
      (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) := by
  have hu : MeasurePreserving (fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => (q.1,q.2.1))
      (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) (μ.prod (sixSampleTreeLaw μ (r+1))) :=
    (MeasurePreserving.id μ).prod measurePreserving_fst
  have hl : MeasurePreserving (fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => (q.1,q.2.2))
      (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) (μ.prod (sixSampleTreeLaw μ r)) :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  exact ((memLp_sixSamplePayoff D hD hPay μ (r+1) x).comp_measurePreserving hu).sub
    ((memLp_sixSamplePayoff D hD hPay μ r x).comp_measurePreserving hl)

lemma integral_sixSampleCorrection (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State) :
    (∫ q, sixSampleCorrection D r x q ∂μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r)))=
      (∫ q, sixSamplePayoff D (r+1) x q ∂μ.prod (sixSampleTreeLaw μ (r+1)))-
        ∫ q, sixSamplePayoff D r x q ∂μ.prod (sixSampleTreeLaw μ r) := by
  have hu : MeasurePreserving (fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => (q.1,q.2.1))
      (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) (μ.prod (sixSampleTreeLaw μ (r+1))) :=
    (MeasurePreserving.id μ).prod measurePreserving_fst
  have hl : MeasurePreserving (fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => (q.1,q.2.2))
      (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) (μ.prod (sixSampleTreeLaw μ r)) :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  have hU := (memLp_sixSamplePayoff D hD hPay μ (r+1) x).integrable (by norm_num)
  have hL := (memLp_sixSamplePayoff D hD hPay μ r x).integrable (by norm_num)
  have hUi : Integrable (fun q => sixSamplePayoff D (r+1) x (q.1,q.2.1))
      (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) := hu.integrable_comp_of_integrable hU
  have hLi : Integrable (fun q => sixSamplePayoff D r x (q.1,q.2.2))
      (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) := hl.integrable_comp_of_integrable hL
  unfold sixSampleCorrection
  rw [integral_sub hUi hLi]
  exact congrArg₂ (fun a b : ℝ => a-b) (hu.hasLaw.integral_comp hU.aestronglyMeasurable)
    (hl.hasLaw.integral_comp hL.aestronglyMeasurable)

omit [MeasurableSpace State] [MeasurableSpace Transition] in
lemma sixSampleOne_formula (D : MultilevelRecursion State Seed Transition ℝ)
    (x : State) (hx : D.isEmpty x=false) (t : SixSampleTree Seed 1) :
    sixSampleEstimate D 1 x t=D.offset x+(1/4)*sixAverage
      (fun s => sixSamplePayoff D 0 x (s,SixSampleTree.zero)) (sixSampleOneMeasurableEquiv Seed t) := by
  cases t with
  | one transition =>
    simp only [sixSampleEstimate,hx,Bool.false_eq_true,ite_false]
    change D.offset x+(1/24)*(∑ j : Fin 6,sixSamplePayoff D 0 x (transition j,SixSampleTree.zero))=
      D.offset x+(1/4)*((1/6)*∑ j : Fin 6,sixSamplePayoff D 0 x (transition j,SixSampleTree.zero))
    ring

omit [MeasurableSpace State] [MeasurableSpace Transition] in
lemma sixSampleStep_formula (D : MultilevelRecursion State Seed Transition ℝ)
    (r : ℕ) (x : State) (hx : D.isEmpty x=false) (t : SixSampleStepData Seed r) :
    sixSampleEstimate D (r+2) x ((sixSampleStepMeasurableEquiv Seed r).symm t)=
      sixAverage (fun q => sixSampleEstimate D (r+1) x q) t.1+
        (1/4)*sixAverage (sixSampleCorrection D r x) t.2 := by
  unfold sixSampleStepMeasurableEquiv
  change (if D.isEmpty x then _ else _) = _
  rw [hx]
  change (1/6)*(∑ j : Fin 6, sixSampleEstimate D (r+1) x (t.1 j))+
    (1/24)*(∑ j : Fin 6, sixSampleCorrection D r x (t.2 j))=_
  unfold sixAverage
  ring

lemma integral_sixSample_step (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State)
    (hx : D.isEmpty x=false) :
    (∫ t, sixSampleEstimate D (r+2) x t ∂sixSampleTreeLaw μ (r+2))=
      (∫ t, sixSampleEstimate D (r+1) x t ∂sixSampleTreeLaw μ (r+1))+
        (1/4)*((∫ q, sixSamplePayoff D (r+1) x q ∂μ.prod (sixSampleTreeLaw μ (r+1)))-
          ∫ q, sixSamplePayoff D r x q ∂μ.prod (sixSampleTreeLaw μ r)) := by
  let f := fun t => sixSampleEstimate D (r+1) x t
  let g := sixSampleCorrection D r x
  let ν := Measure.pi fun _ : Fin 6 => sixSampleTreeLaw μ (r+1)
  let ξ := Measure.pi fun _ : Fin 6 => μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))
  have hf := memLp_sixSampleEstimate D hD hEmpty hOffset hPay μ (r+1) x
  have hg := memLp_sixSampleCorrection D hD hPay μ r x
  have hF := (memLp_sixAverage (sixSampleTreeLaw μ (r+1)) hf).integrable (by norm_num)
  have hG := (memLp_sixAverage (μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))) hg).integrable (by norm_num)
  have hm : Measurable (fun t : SixSampleTree Seed (r+2) => sixSampleEstimate D (r+2) x t) :=
    (measurable_sixSampleEstimate D hD (r+2)).comp (measurable_const.prodMk measurable_id)
  have he := (sixSampleStep_measurePreserving μ r).symm
    (sixSampleStepMeasurableEquiv Seed r)
  have ht := he.hasLaw.integral_comp hm.aestronglyMeasurable
  change (∫ d, sixSampleEstimate D (r+2) x ((sixSampleStepMeasurableEquiv Seed r).symm d) ∂ν.prod ξ)=_ at ht
  rw [← ht]
  simp_rw [sixSampleStep_formula D r x hx]
  have hFi : Integrable (fun d : SixSampleStepData Seed r => sixAverage f d.1) (ν.prod ξ) :=
    measurePreserving_fst.integrable_comp_of_integrable hF
  have hGi : Integrable (fun d : SixSampleStepData Seed r => (1/4:ℝ)*sixAverage g d.2) (ν.prod ξ) :=
    (measurePreserving_snd.integrable_comp_of_integrable hG).const_mul _
  change (∫ d, sixAverage f d.1+(1/4:ℝ)*sixAverage g d.2 ∂ν.prod ξ)=_
  rw [integral_add hFi hGi,
    integral_const_mul,integral_fun_fst,integral_fun_snd]
  simp only [probReal_univ,one_smul]
  rw [integral_sixAverage _ (hf.integrable (by norm_num)),integral_sixAverage _ (hg.integrable (by norm_num)),
    integral_sixSampleCorrection D hD hPay μ r x]

end ProphetSecretary.Analysis
