import ProphetSecretary.Statistics.IndependentKeyLaw
import ProphetSecretary.Statistics.PlannerKernelExpectation
import ProphetSecretary.Statistics.PlannerUniformSampler

/-! # Comparison with the weighted Bellman kernel -/

open MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model

variable {n : ℕ}

lemma independentKeyDensity_eq_scaled (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (hA : A.Nonempty) (hp : ∀ j∈A,0<p j) (i : Fin n) (s : ℝ) :
    (4*p i*plannerWeight B p/plannerWeight A p)*s^B.card*(1-s)^((A.erase i).card-B.card)=
      (4*plannerContraction A p)*plannerKernelDensity A p i B s := by
  have hb := (plannerWeight_pos A p (fun j hj => (hp j hj).le)).ne'
  have hd := (sub_pos.mpr (one_lt_plannerWeight A p hA hp)).ne'
  unfold plannerContraction plannerKernelDensity
  field_simp

lemma map_independentKeyTransition (A : Finset (Fin n)) (p : Fin n → ℝ)
    (hA : A.Nonempty) (hp : ∀ j∈A,0<p j) :
    (((Instance.clocksLaw n).prod (Instance.clocksLaw n)).map
      (fun x => independentKeyTransition A p x.1 x.2))=
      ENNReal.ofReal (1/plannerWeight A p) • Measure.dirac (none,0,∅)+
        ENNReal.ofReal (4*plannerContraction A p) •
          ((plannerKernelLaw A p).map plannerSomeTransition) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_independentKeyTransition A p),
    lintegral_independentKeyTransition A p (fun j hj => (hp j hj).le) f hf,
    lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac' _ hf,
    lintegral_map hf (measurable_plannerSomeTransition n),
    lintegral_plannerKernelLaw A p (fun o => f (plannerSomeTransition o)) (hf.comp (measurable_plannerSomeTransition n))]
  simp only [smul_eq_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro B _
  have hS : Measurable (fun s : ℝ => f (plannerSomeTransition (i,s,B))) :=
    hf.comp ((measurable_plannerSomeTransition n).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  have hK : Measurable (fun s : ℝ => ENNReal.ofReal (plannerKernelDensity A p i B s)) := by
    unfold plannerKernelDensity
    fun_prop
  have hM : Measurable (fun s : ℝ => ENNReal.ofReal (plannerKernelDensity A p i B s)*
      f (plannerSomeTransition (i,s,B))) := hK.mul hS
  rw [← lintegral_const_mul (μ := Instance.uniformClock) _ hM]
  apply lintegral_congr
  intro s
  rw [independentKeyDensity_eq_scaled A B p hA hp i s,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num) (plannerContraction_nonneg A p (fun j hj => (hp j hj).le)))]
  exact mul_assoc _ _ _

lemma integral_independentKeyTransition (A : Finset (Fin n)) (p : Fin n → ℝ)
    (hA : A.Nonempty) (hp : ∀ j∈A,0<p j)
    (f : Option (Fin n) × ℝ × Finset (Fin n) → ℝ) (hf : Measurable f)
    (hbound : ∀ x, |f x|≤1) (hnull : f (none,0,∅)=0) :
    (∫ x, f (independentKeyTransition A p x.1 x.2)
      ∂(Instance.clocksLaw n).prod (Instance.clocksLaw n))=
      (4*plannerContraction A p)*∫ o, f (plannerSomeTransition o) ∂plannerKernelLaw A p := by
  letI : IsProbabilityMeasure (plannerKernelLaw A p) := by
    rw [← plannerTransitionLaw_eq_kernelLaw A p hA hp]
    infer_instance
  letI : IsProbabilityMeasure ((plannerKernelLaw A p).map plannerSomeTransition) :=
    Measure.isProbabilityMeasure_map (measurable_plannerSomeTransition n).aemeasurable
  have hI : Integrable f ((plannerKernelLaw A p).map plannerSomeTransition) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hbound x))
  have h₁ : Integrable f (ENNReal.ofReal (1/plannerWeight A p) • Measure.dirac (none,0,∅)) :=
    (Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hbound x))).smul_measure ENNReal.ofReal_ne_top
  have h₂ := hI.smul_measure (c := ENNReal.ofReal (4*plannerContraction A p)) ENNReal.ofReal_ne_top
  calc
    _ = ∫ o, f o ∂(((Instance.clocksLaw n).prod (Instance.clocksLaw n)).map
        (fun x => independentKeyTransition A p x.1 x.2)) :=
      (integral_map (measurable_independentKeyTransition A p).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [map_independentKeyTransition A p hA hp,integral_add_measure h₁ h₂,
        integral_smul_measure,integral_smul_measure,integral_dirac,hnull,smul_zero,zero_add,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (plannerContraction_nonneg A p (fun j hj => (hp j hj).le))),
        smul_eq_mul,integral_map (measurable_plannerSomeTransition n).aemeasurable hf.aestronglyMeasurable]

end ProphetSecretary.Statistics
