import ProphetSecretary.Reach.TailLifting

/-!
# Cap atoms control discarded means

Every positive excess is displayed at the cap. A common original bound
therefore bounds its mean by that bound times the cap-atom probability.
-/
open MeasureTheory Set
open scoped NNReal Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.tailMean_le_capMass (P : Instance n) (h : ℝ≥0) {H : ℝ}
    (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H) (i : Fin n) :
    (∫ x,tailValue h x ∂P.law i)≤H*((P.cap h).law i).real {(h:ℝ)} := by
  let f : ℝ → ℝ := fun x => if capValue h x=(h:ℝ) then 1 else 0
  have hm : Measurable f := Measurable.ite
    (measurableSet_eq_fun (measurable_capValue h) measurable_const) measurable_const measurable_const
  have hi : Integrable f (P.law i) := Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by dsimp only [f]; split_ifs <;> norm_num)
  have hEq : (∫ x,f x ∂P.law i)=((P.cap h).law i).real {(h:ℝ)} := by
    have hs : MeasurableSet {x : ℝ | capValue h x=(h:ℝ)} :=
      measurableSet_eq_fun (measurable_capValue h) measurable_const
    have hInd := integral_indicator_one (μ:=P.law i) hs
    have he : (∫ x,f x ∂P.law i)=(P.law i).real {x | capValue h x=(h:ℝ)} := by
      simpa only [f,Set.indicator_apply,Set.mem_setOf_eq,Pi.one_apply] using hInd
    rw [he]
    change _=((P.law i).map (capValue h)).real {(h:ℝ)}
    rw [map_measureReal_apply (measurable_capValue h) (measurableSet_singleton _)]
    rfl
  have hP := P.integrable_maximum_of_bounded hcap
  have h := integral_mono_ae
    (integrable_tailValue (P.law i) (P.integrable_maximum_iff.mp hP i) h)
    (hi.const_mul H) (show ∀ᵐ x ∂P.law i,tailValue h x≤H*f x by
      filter_upwards [hcap i] with x hx
      by_cases hc : (h:ℝ)≤x
      · simp only [f,capValue,min_eq_right hc,ite_true,mul_one]
        exact max_le (by linarith only [hx,h.coe_nonneg]) hH
      · have hc' : x<(h:ℝ) := lt_of_not_ge hc
        simp only [f,capValue,min_eq_left hc'.le,if_neg (ne_of_lt hc'),mul_zero]
        exact max_le (sub_nonpos.mpr hc'.le) le_rfl)
  rw [integral_const_mul,hEq] at h
  exact h

end ProphetSecretary.Model
