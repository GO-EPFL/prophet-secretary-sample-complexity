import ProphetSecretary.Analysis.SixSampleLaw
import Mathlib.Probability.Moments.Variance

/-! # Measurability and moments of the six-sample estimator -/

open MeasureTheory
open scoped BigOperators

namespace ProphetSecretary.Analysis

variable {State Seed Transition : Type*}
  [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]

lemma measurable_sixSampleEstimate (D : MultilevelRecursion State Seed Transition ℝ)
    (hD : D.IsMeasurable) (r : ℕ) :
    Measurable (fun z : State × SixSampleTree Seed r => sixSampleEstimate D r z.1 z.2) := by
  have hZero : Measurable (fun x : State => if D.isEmpty x then D.emptyValue x else D.offset x) :=
    Measurable.ite (hD.isEmpty (measurableSet_singleton true)) hD.emptyValue hD.offset
  induction r using Nat.twoStepInduction with
  | zero =>
    have eq : (fun z : State × SixSampleTree Seed 0 => sixSampleEstimate D 0 z.1 z.2)=
        fun z => if D.isEmpty z.1 then D.emptyValue z.1 else D.offset z.1 := by
      funext ⟨x,t⟩
      cases t
      rfl
    rw [eq]
    exact hZero.comp measurable_fst
  | one =>
    have hTerm (j : Fin 6) : Measurable (fun z : State × (Fin 6 → Seed) =>
        let y := D.sample z.1 (z.2 j)
        D.payoff z.1 y (if D.isEmpty (D.child z.1 y) then D.emptyValue (D.child z.1 y)
          else D.offset (D.child z.1 y))) := by
      have hy : Measurable (fun z : State × (Fin 6 → Seed) => D.sample z.1 (z.2 j)) := hD.sample.comp (measurable_fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd))
      have hchild := hD.child.comp (measurable_fst.prodMk hy)
      exact hD.payoff.comp ((measurable_fst.prodMk hy).prodMk (hZero.comp hchild))
    have hBody : Measurable (fun z : State × (Fin 6 → Seed) =>
        sixSampleEstimate D 1 z.1 (.one z.2)) :=
      Measurable.ite ((hD.isEmpty.comp measurable_fst) (measurableSet_singleton true))
        (hD.emptyValue.comp measurable_fst)
        ((hD.offset.comp measurable_fst).add ((Finset.measurable_sum Finset.univ (fun j _ => hTerm j)).const_mul (1/24)))
    have H := hBody.comp (measurable_fst.prodMk
      ((sixSampleOneMeasurableEquiv Seed).measurable.comp measurable_snd))
    have he : (fun z : State × SixSampleTree Seed 1 => sixSampleEstimate D 1 z.1 z.2)=
        (fun z => sixSampleEstimate D 1 z.1 (.one z.2)) ∘
          (fun z => (z.1,sixSampleOneMeasurableEquiv Seed z.2)) := by
      funext ⟨x,t⟩
      cases t
      rfl
    rw [he]
    exact H
  | more r ih₀ ih₁ =>
    have hPair (j : Fin 6) : Measurable (fun z : State × SixSampleStepData Seed r =>
        let y := D.sample z.1 (z.2.2 j).1
        let child := D.child z.1 y
        D.payoff z.1 y (sixSampleEstimate D (r+1) child (z.2.2 j).2.1) -
          D.payoff z.1 y (sixSampleEstimate D r child (z.2.2 j).2.2)) := by
      have hy : Measurable (fun z : State × SixSampleStepData Seed r => D.sample z.1 (z.2.2 j).1) :=
        hD.sample.comp (measurable_fst.prodMk (by fun_prop))
      have hc := hD.child.comp (measurable_fst.prodMk hy)
      have hu := ih₁.comp (hc.prodMk (by fun_prop : Measurable (fun z : State × SixSampleStepData Seed r => (z.2.2 j).2.1)))
      have hl := ih₀.comp (hc.prodMk (by fun_prop : Measurable (fun z : State × SixSampleStepData Seed r => (z.2.2 j).2.2)))
      exact (hD.payoff.comp ((measurable_fst.prodMk hy).prodMk hu)).sub
        (hD.payoff.comp ((measurable_fst.prodMk hy).prodMk hl))
    have hPrev (j : Fin 6) : Measurable (fun z : State × SixSampleStepData Seed r =>
        sixSampleEstimate D (r+1) z.1 (z.2.1 j)) :=
      ih₁.comp (measurable_fst.prodMk (by fun_prop))
    have hBody : Measurable (fun z : State × SixSampleStepData Seed r =>
        sixSampleEstimate D (r+2) z.1 ((sixSampleStepMeasurableEquiv Seed r).symm z.2)) :=
      Measurable.ite ((hD.isEmpty.comp measurable_fst) (measurableSet_singleton true))
        (hD.emptyValue.comp measurable_fst)
        (((Finset.measurable_sum Finset.univ (fun j _ => hPrev j)).const_mul (1/6)).add
          ((Finset.measurable_sum Finset.univ (fun j _ => hPair j)).const_mul (1/24)))
    simpa only [Function.comp_def,MeasurableEquiv.symm_apply_apply] using
      hBody.comp (measurable_fst.prodMk ((sixSampleStepMeasurableEquiv Seed r).measurable.comp measurable_snd))

lemma memLp_sixSampleEstimate (D : MultilevelRecursion State Seed Transition ℝ) (hD : D.IsMeasurable)
    (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (μ : Measure Seed) [IsProbabilityMeasure μ] (r : ℕ) (x : State) :
    MemLp (fun t => sixSampleEstimate D r x t) 2 (sixSampleTreeLaw μ r) :=
  MemLp.of_bound ((measurable_sixSampleEstimate D hD r).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (4+(r:ℝ)/4)
    (ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using sixSampleEstimate_abs_le D hEmpty hOffset hPay r x t))

end ProphetSecretary.Analysis
