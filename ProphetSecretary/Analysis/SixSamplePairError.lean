import ProphetSecretary.Analysis.SixSampleError

/-! # Second moments of the shared-transition correction -/

open MeasureTheory

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

lemma integral_sixSampleCorrection_sq_le (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (hLip : ∀ x y, LipschitzWith 1 (D.payoff x y))
    (v : State → ℝ) (hv : Measurable v) (hvb : ∀ x, |v x|≤5)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (Eu El : ℝ)
    (hEu : ∀ y, (∫ t, (sixSampleEstimate D (r+1) y t-v y)^2 ∂sixSampleTreeLaw μ (r+1))≤Eu)
    (hEl : ∀ y, (∫ t, (sixSampleEstimate D r y t-v y)^2 ∂sixSampleTreeLaw μ r)≤El) (x : State) :
    (∫ q, (sixSampleCorrection D r x q)^2
      ∂μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r)))≤2*(Eu+El) := by
  let ν := μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r))
  let U := fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => sixSampleChildError D v (r+1) x (q.1,q.2.1)
  let L := fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => sixSampleChildError D v r x (q.1,q.2.2)
  have hu : MeasurePreserving (fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => (q.1,q.2.1))
      ν (μ.prod (sixSampleTreeLaw μ (r+1))) := (MeasurePreserving.id μ).prod measurePreserving_fst
  have hl : MeasurePreserving (fun q : Seed × (SixSampleTree Seed (r+1) × SixSampleTree Seed r) => (q.1,q.2.2))
      ν (μ.prod (sixSampleTreeLaw μ r)) := (MeasurePreserving.id μ).prod measurePreserving_snd
  have hiu := integrable_sixSampleChildError D hD hEmpty hOffset hPay v hv hvb μ (r+1) x
  have hil := integrable_sixSampleChildError D hD hEmpty hOffset hPay v hv hvb μ r x
  have hU : Integrable U ν := hu.integrable_comp_of_integrable hiu
  have hL : Integrable L ν := hl.integrable_comp_of_integrable hil
  have heU : (∫ q, U q ∂ν)=∫ q, sixSampleChildError D v (r+1) x q ∂μ.prod (sixSampleTreeLaw μ (r+1)) :=
    hu.hasLaw.integral_comp hiu.aestronglyMeasurable
  have heL : (∫ q, L q ∂ν)=∫ q, sixSampleChildError D v r x q ∂μ.prod (sixSampleTreeLaw μ r) :=
    hl.hasLaw.integral_comp hil.aestronglyMeasurable
  have hUB := heU.le.trans (integral_sixSampleChildError_le D hD hEmpty hOffset hPay v hv hvb μ (r+1) Eu hEu x)
  have hLB := heL.le.trans (integral_sixSampleChildError_le D hD hEmpty hOffset hPay v hv hvb μ r El hEl x)
  have hP : ∀ q, (sixSampleCorrection D r x q)^2≤2*(U q+L q) := sixSampleCorrection_sq_le D hLip v r x
  have hI := (memLp_sixSampleCorrection D hD hPay μ r x).integrable_sq
  calc
    _ ≤ ∫ q, 2*(U q+L q) ∂ν := integral_mono hI ((hU.add hL).const_mul 2) hP
    _ = 2*((∫ q, U q ∂ν)+(∫ q, L q ∂ν)) := by rw [integral_const_mul,integral_add hU hL]
    _ ≤ _ := by linarith only [hUB,hLB]

end ProphetSecretary.Analysis
