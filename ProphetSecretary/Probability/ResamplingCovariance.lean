import ProphetSecretary.Probability.CandidateValue
import ProphetSecretary.Reach.TailLifting
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw

/-!
# Covariance under independent candidate resampling

The replacement execution is independent of the omitted original value.
This follows from coordinate erasure and the product law, while retaining
all arrival clocks and independent policy randomness.
-/
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

lemma Instance.replaceValue_oldValue_independent (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) :
    IndepFun (Instance.replaceValue i) (fun z : World n Seed × ℝ => z.1.1 i)
      ((P.worldLaw ν).prod (P.law i)) := by
  let K := (Instance.clocksLaw n).prod ν
  have h := indepFun_with_seed (measurable_eraseCoordinate i (0:ℝ)) (measurable_pi_apply i)
    (eraseCoordinate_independent P.law i 0) (ν:=K.prod (P.law i))
  let restore : (Fin n → ℝ) × (((Fin n → ℝ) × Seed) × ℝ) → World n Seed :=
    fun z => (Function.update z.1 i z.2.2,z.2.1)
  have hm : Measurable restore := by
    apply Measurable.prodMk
    · apply measurable_pi_lambda
      intro j
      by_cases hj : j=i
      · subst j
        simpa only [restore,Function.update_self,Function.comp_def] using measurable_snd.comp measurable_snd
      · simpa only [restore,Function.update_of_ne hj,Function.comp_def] using
          (measurable_pi_apply j).comp measurable_fst
    · exact measurable_fst.comp measurable_snd
  have h₂ := h.comp hm measurable_id
  have hp := measurePreserving_prodAssoc P.valuesLaw K (P.law i)
  have h₃ := indepFun_pullback hp
    (hm.comp ((measurable_eraseCoordinate i 0).comp measurable_fst |>.prodMk measurable_snd))
    ((measurable_pi_apply i).comp measurable_fst) h₂
  convert h₃ using 1
  · funext z
    simp only [Function.comp_apply,restore,Instance.replaceValue,eraseCoordinate,Function.update_idem]
    rfl
  · rfl
  · rfl

/-- The exact two-copy covariance identity, before any monotonicity argument. -/
theorem Instance.resampling_covariance_identity (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y)
    (hyB : ∀ a,|y a|≤1) (F : World n Seed → ℝ) (hF : Measurable F)
    (hFB : ∀ ω,|F ω|≤1) :
    (∫ z : World n Seed × ℝ,
      (y (z.1.1 i)-y z.2)*(F (Instance.replaceValue i z)-F z.1)
        ∂(P.worldLaw ν).prod (P.law i))=
      2*(∫ ω : World n Seed,((∫ a,y a ∂P.law i)-y (ω.1 i))*F ω ∂P.worldLaw ν) := by
  let μ := P.worldLaw ν
  let ρ := μ.prod (P.law i)
  let Y : World n Seed → ℝ := fun ω => y (ω.1 i)
  have hY : Measurable Y := hy.comp ((measurable_pi_apply i).comp measurable_fst)
  have hYI : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hyB (ω.1 i))
  have hFI : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hFB ω)
  have hYF : Integrable (fun ω => Y ω*F ω) μ := by
    apply Integrable.of_bound (hY.mul hF).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      change ‖Y ω*F ω‖≤1
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ (hyB _) (abs_nonneg _) (hFB _)
  have hrep := P.replaceValue_measurePreserving ν i
  have hOld : MeasurePreserving (fun z : World n Seed × ℝ => z.1.1 i) ρ (P.law i) :=
    (P.world_value_measurePreserving ν i).comp measurePreserving_fst
  have hR := (P.replaceValue_oldValue_independent ν i).symm.comp hy hF
  have hOldYI : Integrable (fun z : World n Seed × ℝ => y (z.1.1 i)) ρ :=
    hYI.comp_fst (P.law i)
  have hNewFI : Integrable (fun z : World n Seed × ℝ => F (Instance.replaceValue i z)) ρ :=
    hrep.integrable_comp_of_integrable hFI
  have hCross := hR.integrable_mul hOldYI hNewFI
  have hFreshYI : Integrable y (P.law i) := Integrable.of_bound hy.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hyB a)
  have hCross' : Integrable (fun z : World n Seed × ℝ => y z.2*F z.1) ρ := by
    simpa only [mul_comm] using hFI.mul_prod hFreshYI
  have hDiagOld : Integrable (fun z : World n Seed × ℝ => y (z.1.1 i)*F z.1) ρ :=
    hYF.comp_fst (P.law i)
  have hDiagNew : Integrable (fun z : World n Seed × ℝ => y z.2*F (Instance.replaceValue i z)) ρ := by
    have h := hrep.integrable_comp_of_integrable hYF
    simpa only [Function.comp_def,Y,Instance.replaceValue,Function.update_self] using h
  have hNewEq : (∫ z : World n Seed × ℝ,y z.2*F (Instance.replaceValue i z) ∂ρ)=
      ∫ ω,Y ω*F ω ∂μ := by
    simpa only [Function.comp_apply,Y,Instance.replaceValue,Function.update_self] using
      hrep.hasLaw.integral_comp hYF.aestronglyMeasurable
  have hCrossEq : (∫ z : World n Seed × ℝ,y (z.1.1 i)*F (Instance.replaceValue i z) ∂ρ)=
      (∫ a,y a ∂P.law i)*(∫ ω,F ω ∂μ) := by
    have he := hR.integral_mul_eq_mul_integral hOldYI.aestronglyMeasurable hNewFI.aestronglyMeasurable
    simp only [Pi.mul_apply,Function.comp_apply] at he
    rw [he]
    have h₁ : (∫ z : World n Seed × ℝ,y (z.1.1 i) ∂ρ)=∫ a,y a ∂P.law i :=
      hOld.hasLaw.integral_comp hy.aestronglyMeasurable
    have h₂ : (∫ z : World n Seed × ℝ,F (Instance.replaceValue i z) ∂ρ)=∫ ω,F ω ∂μ :=
      hrep.hasLaw.integral_comp hF.aestronglyMeasurable
    rw [h₁,h₂]
  have hExpand : (fun z : World n Seed × ℝ =>
      (y (z.1.1 i)-y z.2)*(F (Instance.replaceValue i z)-F z.1))=
      fun z => (y (z.1.1 i)*F (Instance.replaceValue i z)+y z.2*F z.1)-
        (y (z.1.1 i)*F z.1+y z.2*F (Instance.replaceValue i z)) := by
    funext z
    ring
  change Integrable (fun z : World n Seed × ℝ => y (z.1.1 i)*F (Instance.replaceValue i z)) ρ at hCross
  rw [hExpand,integral_sub (f:=fun z : World n Seed × ℝ => y (z.1.1 i)*F (Instance.replaceValue i z)+y z.2*F z.1)
    (g:=fun z => y (z.1.1 i)*F z.1+y z.2*F (Instance.replaceValue i z)) (hCross.add hCross') (hDiagOld.add hDiagNew),
    integral_add hCross hCross',integral_add hDiagOld hDiagNew,hNewEq,hCrossEq]
  have hOldEq : (∫ z : World n Seed × ℝ,y (z.1.1 i)*F z.1 ∂ρ)=∫ ω,Y ω*F ω ∂μ := by
    simpa only [probReal_univ,one_smul] using integral_fun_fst (ν:=P.law i) (fun ω => Y ω*F ω)
  have hCrossEq' : (∫ z : World n Seed × ℝ,y z.2*F z.1 ∂ρ)=
      (∫ a,y a ∂P.law i)*(∫ ω,F ω ∂μ) := by
    simpa only [mul_comm] using integral_prod_mul F y
  rw [hOldEq,hCrossEq']
  have he : (fun ω : World n Seed => ((∫ a,y a ∂P.law i)-y (ω.1 i))*F ω)=
      fun ω => (∫ a,y a ∂P.law i)*F ω-Y ω*F ω := by funext ω; ring
  rw [he,integral_sub (hFI.const_mul _) hYF,integral_const_mul]
  ring

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

lemma opposite_monotone_abs_identity {y f : ℝ → ℝ} (hy : Monotone y) (hf : Antitone f)
    (a b : ℝ) : (y a-y b)*(f b-f a)=|y a-y b| *|f a-f b| := by
  rw [abs_sub_comm (f a),← abs_mul]
  apply (abs_of_nonneg _).symm
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hy hab)) (sub_nonpos.mpr (hf hab))
  · exact mul_nonneg (sub_nonneg.mpr (hy hba)) (sub_nonneg.mpr (hf hba))

/-- For an increasing value observable and an antitone execution response,
the exact covariance is the weighted absolute resampling difference. -/
theorem Instance.resampling_absolute_covariance (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y)
    (hyB : ∀ a,|y a|≤1) (hyM : Monotone y)
    (F : World n Seed → ℝ) (hF : Measurable F) (hFB : ∀ ω,|F ω|≤1)
    (hAnti : ∀ ω : World n Seed,Antitone (fun a => F (Instance.replaceValue i (ω,a)))) :
    (∫ z : World n Seed × ℝ,
      |y (z.1.1 i)-y z.2| *|F z.1-F (Instance.replaceValue i z)|
        ∂(P.worldLaw ν).prod (P.law i))=
      2*(∫ ω : World n Seed,((∫ a,y a ∂P.law i)-y (ω.1 i))*F ω ∂P.worldLaw ν) := by
  rw [← P.resampling_covariance_identity ν i y hy hyB F hF hFB]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    have h := opposite_monotone_abs_identity hyM (hAnti z.1) (z.1.1 i) z.2
    simpa only [Instance.replaceValue,Function.update_eq_self] using h.symm

end ProphetSecretary.Model
