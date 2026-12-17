import ProphetSecretary.Model.SingleIdentityAfter
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Refreshing unseen offers at a deterministic time

A seen offer retains both its value and its clock. An unseen offer receives
an independent value and a fresh uniform clock on the remaining interval.
The resulting pair has the original law.
-/
open MeasureTheory Set
namespace ProphetSecretary.Model

variable {E : Type*} [MeasurableSpace E]

noncomputable def refreshOffer (t : ℝ) (z : (E×ℝ)×(E×ℝ)) : E×ℝ :=
  if z.1.2<t then z.1 else (z.2.1,Instance.tailClock t z.2.2)

lemma measurable_refreshOffer (t : ℝ) : Measurable (@refreshOffer E t) :=
  Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_const)
    measurable_fst ((measurable_fst.comp measurable_snd).prodMk
      ((Instance.measurable_tailClock t).comp (measurable_snd.comp measurable_snd)))

lemma refreshOffer_measurePreserving (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0≤t) (ht1 : t<1) :
    MeasurePreserving (refreshOffer t) ((μ.prod Instance.uniformClock).prod
      (μ.prod Instance.uniformClock)) (μ.prod Instance.uniformClock) := by
  let κ := μ.prod Instance.uniformClock
  let B : Set (E×ℝ) := {z | z.2<t}
  let C : Set (E×ℝ) := {z | t≤z.2}
  let f : E×ℝ → E×ℝ := fun z => (z.1,Instance.tailClock t z.2)
  have hB : MeasurableSet B := measurableSet_lt measurable_snd measurable_const
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_snd
  have hf : Measurable f := measurable_fst.prodMk ((Instance.measurable_tailClock t).comp measurable_snd)
  have hCeq : C=(univ:Set E)×ˢ Ici t := by ext z; simp only [C,mem_setOf_eq,mem_prod,mem_univ,mem_Ici,true_and]
  have hTail : κ.restrict C=ENNReal.ofReal (1-t) • κ.map f := by
    have hprod : κ.map f=μ.prod (Instance.uniformClock.map (Instance.tailClock t)) :=
      ((MeasurePreserving.id μ).prod
        (show MeasurePreserving (Instance.tailClock t) Instance.uniformClock
          (Instance.uniformClock.map (Instance.tailClock t)) from ⟨Instance.measurable_tailClock t,rfl⟩)).map_eq
    rw [hCeq]
    change κ.restrict ((univ:Set E)×ˢ Ici t)=_
    rw [← Measure.prod_restrict,Measure.restrict_univ,Instance.uniformClock_restrict_Ici ht0 ht1,
      Measure.prod_smul_right,← hprod]
  have hCm : κ C=ENNReal.ofReal (1-t) := by
    rw [hCeq]
    change (μ.prod Instance.uniformClock) ((univ:Set E)×ˢ Ici t)=_
    rw [Measure.prod_prod,measure_univ,one_mul]
    have h := Instance.uniformClock_real_Ici ht0 ht1.le
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal h)
  refine ⟨measurable_refreshOffer t,?_⟩
  ext A hA : 1
  rw [Measure.map_apply (measurable_refreshOffer t) hA]
  have he : refreshOffer t ⁻¹' A=((A∩B)×ˢ univ)∪(C×ˢ (f ⁻¹' A)) := by
    ext z
    simp only [mem_preimage,mem_union,mem_prod,mem_inter_iff,mem_univ,and_true]
    unfold refreshOffer
    by_cases ht : z.1.2<t
    · simp only [B,mem_setOf_eq,ht,ite_true,and_true,C,not_le.mpr ht,false_and,or_false]
    · simp only [B,mem_setOf_eq,ht,ite_false,and_false,C,le_of_not_gt ht,true_and,false_or]
      rfl
  have hd : Disjoint ((A∩B)×ˢ (univ:Set (E×ℝ))) (C×ˢ (f ⁻¹' A)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨_,hb⟩,_⟩ ⟨hc,_⟩
    exact not_lt_of_ge (show t≤z.1.2 from hc) (show z.1.2<t from hb)
  rw [he,measure_union hd (hC.prod (hf hA)),Measure.prod_prod,Measure.prod_prod,
    measure_univ,mul_one,hCm]
  have hT := congrArg (fun ν : Measure (E×ℝ) => ν A) hTail
  rw [Measure.restrict_apply hA,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hf hA] at hT
  rw [← hT]
  have heC : A∩C=A\B := by ext z; simp [B,C,not_lt]
  rw [heC]
  exact measure_inter_add_sdiff A hB

end ProphetSecretary.Model

namespace ProphetSecretary.Model
open scoped Classical

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

noncomputable def refreshOfferFamily (i : ι) (t : ℝ)
    (z : (ι → E×ℝ)×(ι → E×ℝ)) : ι → E×ℝ :=
  fun j => if j=i then z.1 j else refreshOffer t (z.1 j,z.2 j)

omit [Fintype ι] in
lemma measurable_refreshOfferFamily (i : ι) (t : ℝ) :
    Measurable (refreshOfferFamily (E:=E) i t) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j=i
  · simpa only [refreshOfferFamily,if_pos hj,Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst
  · simpa only [refreshOfferFamily,if_neg hj,Function.comp_def] using
      (measurable_refreshOffer t).comp (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))

/-- Refresh every unseen offer except a distinguished candidate. -/
lemma refreshOfferFamily_measurePreserving (μ : ι → Measure E)
    [∀ j,IsProbabilityMeasure (μ j)] (i : ι) {t : ℝ} (ht0 : 0≤t) (ht1 : t<1) :
    MeasurePreserving (refreshOfferFamily i t)
      ((Measure.pi (fun j => (μ j).prod Instance.uniformClock)).prod
        (Measure.pi (fun j => (μ j).prod Instance.uniformClock)))
      (Measure.pi (fun j => (μ j).prod Instance.uniformClock)) := by
  let κ := fun j => (μ j).prod Instance.uniformClock
  let F (j : ι) : (E×ℝ)×(E×ℝ) → E×ℝ :=
    if j=i then Prod.fst else refreshOffer t
  have hF (j : ι) : MeasurePreserving (F j) ((κ j).prod (κ j)) (κ j) := by
    by_cases hj : j=i
    · simpa only [F,if_pos hj] using (measurePreserving_fst (μ:=κ j) (ν:=κ j))
    · simpa only [F,if_neg hj] using refreshOffer_measurePreserving (μ j) ht0 ht1
  have hPack := (measurePreserving_arrowProdEquivProdArrow (E×ℝ) (E×ℝ) ι κ κ).symm
    (MeasurableEquiv.arrowProdEquivProdArrow (E×ℝ) (E×ℝ) ι)
  have h := (measurePreserving_pi _ _ hF).comp hPack
  convert h using 1
  funext z j
  simp only [Function.comp_apply,F,refreshOfferFamily]
  by_cases hj : j=i <;> simp only [hj,ite_true,ite_false] <;> rfl

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

noncomputable def Instance.offerPairsLaw (P : Instance n) : Measure (Fin n → ℝ×ℝ) :=
  Measure.pi (fun j => (P.law j).prod Instance.uniformClock)

instance Instance.offerPairsLaw_probability (P : Instance n) : IsProbabilityMeasure P.offerPairsLaw := by
  dsimp only [Instance.offerPairsLaw]
  infer_instance

def worldOfferPairs (ω : World n Seed) : (Fin n → ℝ×ℝ)×Seed :=
  (fun j => (ω.1 j,ω.2.1 j),ω.2.2)

def offerPairsWorld (z : (Fin n → ℝ×ℝ)×Seed) : World n Seed :=
  ((fun j => (z.1 j).1),(fun j => (z.1 j).2),z.2)

lemma Instance.worldOfferPairs_measurePreserving (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] :
    MeasurePreserving worldOfferPairs (P.worldLaw ν) (P.offerPairsLaw.prod ν) := by
  have h₁ := (measurePreserving_prodAssoc P.valuesLaw (Instance.clocksLaw n) ν).symm MeasurableEquiv.prodAssoc
  have h₂ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) P.law
    (fun _ => Instance.uniformClock)).symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  exact (h₂.prod (MeasurePreserving.id ν)).comp h₁

lemma Instance.offerPairsWorld_measurePreserving (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] :
    MeasurePreserving offerPairsWorld (P.offerPairsLaw.prod ν) (P.worldLaw ν) := by
  have h₁ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) P.law
    (fun _ => Instance.uniformClock)).prod (MeasurePreserving.id ν)
  exact (measurePreserving_prodAssoc P.valuesLaw (Instance.clocksLaw n) ν).comp h₁

noncomputable def refreshWorldOffers (i : Fin n) (t : ℝ)
    (z : World n Seed × (Fin n → ℝ×ℝ)) : World n Seed :=
  offerPairsWorld (refreshOfferFamily i t ((worldOfferPairs z.1).1,z.2),z.1.2.2)

/-- All pending values and clocks, apart from the candidate, are refreshed
without changing the original joint online law or independent seed. -/
lemma Instance.refreshWorldOffers_measurePreserving (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) {t : ℝ} (ht0 : 0≤t) (ht1 : t<1) :
    MeasurePreserving (refreshWorldOffers i t) ((P.worldLaw ν).prod P.offerPairsLaw) (P.worldLaw ν) := by
  have h₁ := (P.worldOfferPairs_measurePreserving ν).prod (MeasurePreserving.id P.offerPairsLaw)
  have h₂ := measurePreserving_swap_last P.offerPairsLaw ν P.offerPairsLaw
  have h₃ := (refreshOfferFamily_measurePreserving P.law i ht0 ht1).prod (MeasurePreserving.id ν)
  exact (P.offerPairsWorld_measurePreserving ν).comp (h₃.comp (h₂.comp h₁))

end ProphetSecretary.Model

namespace ProphetSecretary.Probability
open MeasureTheory
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- An observable weight is unchanged by a law-preserving fresh-future draw. -/
theorem weighted_refresh_integral (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Ω×Ξ → Ω) (hR : MeasurePreserving R (μ.prod ν) μ)
    (G F : Ω → ℝ) (hG : Measurable G) (hF : Measurable F)
    (hI : Integrable (fun ω => G ω*F ω) μ)
    (hInv : ∀ᵐ z ∂μ.prod ν,G (R z)=G z.1) :
    (∫ ω,G ω*F ω ∂μ)=∫ ω,G ω*(∫ ξ,F (R (ω,ξ)) ∂ν) ∂μ := by
  have hComp := hR.integrable_comp_of_integrable hI
  have he : (fun z : Ω×Ξ => G (R z)*F (R z))=ᵐ[μ.prod ν]
      (fun z => G z.1*F (R z)) := hInv.mono fun z hz => by
        change G (R z)*F (R z)=G z.1*F (R z)
        rw [hz]
  have hJ : Integrable (fun z : Ω×Ξ => G z.1*F (R z)) (μ.prod ν) := hComp.congr he
  have hEq : (∫ z : Ω×Ξ,G (R z)*F (R z) ∂μ.prod ν)=∫ ω,G ω*F ω ∂μ :=
    hR.hasLaw.integral_comp (hG.mul hF).aestronglyMeasurable
  rw [← hEq,integral_congr_ae he,integral_prod _ hJ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    change (∫ ξ,G ω*F (R (ω,ξ)) ∂ν)=G ω*(∫ ξ,F (R (ω,ξ)) ∂ν)
    exact integral_const_mul _ _

end ProphetSecretary.Probability
