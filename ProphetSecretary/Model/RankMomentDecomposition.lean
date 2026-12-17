import ProphetSecretary.Model.ValueResponseIntegrals

/-!
# First moments split by value and rank

Values below a cutoff contribute at most the cutoff times the positive
count. Values in a measurable eligible set contribute at most its mass
when offers are at most one. The remaining first moment is controlled
by the probability of selecting an outside value.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Instance.outsideTailFirstMoment (P : Instance n)
    (E : Fin n → Set ℝ) (b : ℝ) : ℝ :=
  ∑ i, ∫ x, if b≤x ∧ x∉E i then x else 0 ∂P.law i

lemma Instance.integrable_outsideTailValue (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (E : Fin n → Set ℝ) (hE : ∀ i,MeasurableSet (E i)) (b : ℝ) (i : Fin n) :
    Integrable (fun x => if b≤x ∧ x∉E i then x else 0) (P.law i) := by
  have he : (fun x => if b≤x ∧ x∉E i then x else 0)=(Ici b ∩ (E i)ᶜ).indicator id := by
    funext x
    simp only [Set.indicator_apply,Set.mem_inter_iff,Set.mem_Ici,Set.mem_compl_iff,id_eq]
  rw [he]
  exact (P.integrable_maximum_iff.mp hP i).indicator (measurableSet_Ici.inter (hE i).compl)

lemma integral_membership_indicator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (E : Set ℝ) (hE : MeasurableSet E) :
    (∫ x,if x∈E then (1:ℝ) else 0 ∂μ)=μ.real E := by
  simpa only [Set.indicator_apply,Pi.one_apply] using integral_indicator_one (μ := μ) hE

/-- The deterministic decomposition integrated under arbitrary finite
independent bounded laws. -/
theorem Instance.totalFirstMoment_rank_decomposition (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (E : Fin n → Set ℝ) (hE : ∀ i,MeasurableSet (E i)) {b : ℝ} (hb : 0≤b) :
    P.totalFirstMoment≤b*P.positiveCount+(∑ i,(P.law i).real (E i))+
      P.outsideTailFirstMoment E b := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hi (i : Fin n) := P.integrable_maximum_iff.mp hP i
  have hPos (i : Fin n) : Integrable (fun x : ℝ => if 0<x then (1:ℝ) else 0) (P.law i) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ioi
  have hElig (i : Fin n) : Integrable (fun x : ℝ => if x∈E i then (1:ℝ) else 0) (P.law i) :=
    (integrable_const (1:ℝ)).indicator (hE i)
  have hSum : P.totalFirstMoment≤∑ i,
      (b*(P.law i).real (Ioi 0)+(P.law i).real (E i)+
        ∫ x,if b≤x ∧ x∉E i then x else 0 ∂P.law i) := by
    apply Finset.sum_le_sum
    intro i _
    have hI := P.integrable_outsideTailValue hP E hE b i
    have hm := integral_mono_ae (hi i) (((hPos i).const_mul b).add (hElig i) |>.add hI) (by
      filter_upwards [P.nonnegative i,hcap i] with x hx hx1
      change x≤b*(if 0<x then 1 else 0)+(if x∈E i then 1 else 0)+
        (if b≤x ∧ x∉E i then x else 0)
      by_cases hxp : 0<x
      · rw [if_pos hxp]
        by_cases hxE : x∈E i
        · rw [if_pos hxE,if_neg (by simp [hxE] : ¬(b≤x ∧ x∉E i))]
          linarith only [hb,hx1]
        · rw [if_neg hxE]
          by_cases hbx : b≤x
          · rw [if_pos ⟨hbx,hxE⟩]
            linarith only [hb]
          · rw [if_neg (fun h => hbx h.1)]
            linarith only [not_le.mp hbx]
      · have hx0 : x=0 := le_antisymm (not_lt.mp hxp) hx
        subst x
        simp only [lt_self_iff_false,if_false,mul_zero,zero_add,add_zero,ite_self]
        split_ifs <;> norm_num)
    have he1 : (∫ x, (b*(if 0<x then (1:ℝ) else 0)+(if x∈E i then 1 else 0))+
        (if b≤x ∧ x∉E i then x else 0) ∂P.law i)=
        (∫ x,b*(if 0<x then (1:ℝ) else 0)+(if x∈E i then 1 else 0) ∂P.law i)+
        (∫ x,if b≤x ∧ x∉E i then x else 0 ∂P.law i) :=
      integral_add (((hPos i).const_mul b).add (hElig i)) hI
    have he2 : (∫ x,b*(if 0<x then (1:ℝ) else 0)+(if x∈E i then 1 else 0) ∂P.law i)=
        (∫ x,b*(if 0<x then (1:ℝ) else 0) ∂P.law i)+
        (∫ x,if x∈E i then (1:ℝ) else 0 ∂P.law i) :=
      integral_add ((hPos i).const_mul b) (hElig i)
    dsimp only [Pi.add_apply] at hm
    rw [he1,he2,integral_const_mul] at hm
    have he := integral_membership_indicator (P.law i) (E i) (hE i)
    have hp : (∫ x : ℝ,if 0<x then (1:ℝ) else 0 ∂P.law i)=(P.law i).real (Ioi 0) :=
      integral_membership_indicator (P.law i) (Ioi 0) measurableSet_Ioi
    rw [he,hp] at hm
    exact hm
  convert hSum using 1
  simp only [Instance.positiveCount,Instance.tailCount,Instance.outsideTailFirstMoment,
    Finset.sum_add_distrib,Finset.mul_sum,Measure.real]

/-- Integrating a fixed-value selection lower bound uses the original
marginal laws, including every atom at the cutoff. -/
theorem RandomizedPolicy.outsideTailFirstMoment_selection_bound (π : RandomizedPolicy n)
    (P : Instance n) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (E : Fin n → Set ℝ) (hE : ∀ i,MeasurableSet (E i)) (b κ : ℝ)
    (hLower : ∀ i x,0≤x → x≤1 → b≤x → x∉E i →
      κ*x≤π.rule.selectionProbabilityAtValue P π.seedLaw i x) :
    κ*P.outsideTailFirstMoment E b≤π.selectedResponse P (fun i x => if x∉E i then 1 else 0) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hψ (i : Fin n) : Measurable (fun x : ℝ => if x∉E i then (1:ℝ) else 0) :=
    Measurable.ite (hE i).compl measurable_const measurable_const
  have hbψ (i : Fin n) (x : ℝ) : |if x∉E i then (1:ℝ) else 0|≤1 := by split_ifs <;> norm_num
  rw [π.selectedResponse_eq_marginal_integrals P _ hψ hbψ]
  unfold Instance.outsideTailFirstMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← integral_const_mul]
  have hI := P.integrable_outsideTailValue hP E hE b i
  have hs (i : Fin n) : MeasurableSet {ω : π.World |
      π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i} :=
    π.rule.measurableSet_actualSelects π.measurable_rule (by fun_prop)
      (fun _ => by fun_prop) (fun _ => by fun_prop) Finset.univ i
  have hJ := P.integrable_eventProbabilityAtValue_weight π.seedLaw _ (hs i) i _ (hψ i) (hbψ i)
  apply integral_mono_ae (hI.const_mul κ) hJ
  filter_upwards [P.nonnegative i,hcap i] with x hx hx1
  change κ*(if b≤x ∧ x∉E i then x else 0)≤
    π.rule.selectionProbabilityAtValue P π.seedLaw i x*(if x∉E i then 1 else 0)
  by_cases hxE : x∈E i
  · simp only [hxE,not_true_eq_false,and_false,if_false,mul_zero,le_refl]
  · rw [if_pos hxE,mul_one]
    by_cases hbx : b≤x
    · rw [if_pos ⟨hbx,hxE⟩]
      exact hLower i x hx hx1 hbx hxE
    · rw [if_neg (fun h => hbx h.1),mul_zero]
      exact (π.rule.selectionProbabilityAtValue_mem_unit P π.seedLaw i x).1

end ProphetSecretary.Model
