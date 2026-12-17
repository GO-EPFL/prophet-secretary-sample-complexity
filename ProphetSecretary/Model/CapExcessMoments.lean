import ProphetSecretary.Model.ExcessOverlap
import ProphetSecretary.Reach.Clipping

/-!
# Moments of discarded cap excesses

The excess instance is a coordinatewise image of the original independent
instance. Its sum and maximum give the overlap in the reward endpoint proof.
-/
open MeasureTheory Set
open scoped Classical NNReal BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Instance.excess (P : Instance n) (h : ℝ≥0) : Instance n :=
  P.mapValues (fun _ => tailValue h) (fun _ => measurable_tailValue h)
    (fun _ => Filter.Eventually.of_forall (tailValue_nonnegative h))

lemma Instance.excess_totalFirstMoment (P : Instance n) (h : ℝ≥0) :
    (P.excess h).totalFirstMoment=P.tailSum h := by
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (measurable_tailValue h).aemeasurable aestronglyMeasurable_id

lemma maximum_tailValue (h : ℝ≥0) (x : Fin n → ℝ) :
    Instance.maximum (tailValue h ∘ x)=tailValue h (Instance.maximum x) := by
  apply le_antisymm
  · apply Instance.maximum_le _ (tailValue_nonnegative _ _)
    intro i
    apply max_le_max_right
    exact sub_le_sub_right (Instance.le_maximum x i) _
  · apply max_le _ (Instance.maximum_nonnegative _)
    apply sub_le_iff_le_add.mpr
    apply Instance.maximum_le _ (add_nonneg (Instance.maximum_nonnegative _) h.coe_nonneg)
    intro i
    have hi := Instance.le_maximum (tailValue h ∘ x) i
    have he := sub_capValue_eq_tailValue h (x i)
    have hc := min_le_right (x i) (h:ℝ)
    change x i-capValue h (x i)=tailValue h (x i) at he
    dsimp only [Function.comp_apply] at hi
    change capValue h (x i)≤(h:ℝ) at hc
    linarith only [hi,he,hc]

lemma Instance.excess_expectedMaximum (P : Instance n) (h : ℝ≥0)
    (hP : Integrable Instance.maximum P.valuesLaw) :
    (P.excess h).expectedMaximum=P.expectedMaximum-(P.cap h).expectedMaximum := by
  have hp := P.mapValues_measurePreserving (fun _ => tailValue h)
    (fun _ => measurable_tailValue h) (fun _ => Filter.Eventually.of_forall (tailValue_nonnegative h))
  have he : (P.excess h).expectedMaximum=
      ∫ x : Fin n → ℝ,tailValue h (Instance.maximum x) ∂P.valuesLaw := by
    change (∫ x,Instance.maximum x ∂(P.excess h).valuesLaw)=_
    have heq : (∫ x : Fin n → ℝ,Instance.maximum (fun i => tailValue h (x i)) ∂P.valuesLaw)=
        ∫ x,Instance.maximum x ∂(P.excess h).valuesLaw :=
      hp.hasLaw.integral_comp Instance.measurable_maximum.aestronglyMeasurable
    rw [← heq]
    congr 1
    funext x
    exact maximum_tailValue h x
  rw [he,P.cap_expectedMaximum h]
  have hf : (fun x : Fin n → ℝ => tailValue h (Instance.maximum x))=
      fun x => Instance.maximum x-min (Instance.maximum x) (h:ℝ) := by
    funext x
    exact (sub_capValue_eq_tailValue h (Instance.maximum x)).symm
  rw [hf,integral_sub hP (show Integrable (fun x : Fin n → ℝ => min (Instance.maximum x) (h:ℝ)) P.valuesLaw from hP.inf (integrable_const _))]
  rfl

lemma Instance.excess_bounded (P : Instance n) (h : ℝ≥0) {H : ℝ} (hH : 0≤H)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H) : ∀ i,∀ᵐ x ∂(P.excess h).law i,x≤H := by
  intro i
  apply (ae_map_iff (measurable_tailValue h).aemeasurable measurableSet_Iic).mpr
  filter_upwards [hcap i] with x hx
  exact max_le (by linarith only [hx,h.coe_nonneg]) hH

/-- Squared discarded means retain the excess apart from three times overlap. -/
theorem Instance.cap_excess_squared_means (P : Instance n) (h : ℝ≥0) {H : ℝ}
    (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (he : P.tailSum h≤H) :
    P.tailSum h^2-3*H*(P.tailSum h-P.expectedMaximum+(P.cap h).expectedMaximum)≤
      ∑ i,(∫ x,tailValue h x ∂P.law i)^2 := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hg := (P.excess h).sum_squared_means_ge_overlap hH (P.excess_bounded h hH hcap)
  have hd := (P.excess h).expectedMaximum_le_totalFirstMoment
    ((P.excess h).integrable_maximum_of_bounded (P.excess_bounded h hH hcap))
  rw [P.excess_totalFirstMoment h,P.excess_expectedMaximum h hP] at hg hd
  have hmeans : (∑ i,(∫ x,x ∂(P.excess h).law i)^2)=
      ∑ i,(∫ x,tailValue h x ∂P.law i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact integral_map (measurable_tailValue h).aemeasurable aestronglyMeasurable_id
  rw [hmeans] at hg
  have hmul := mul_le_mul_of_nonneg_right (by linarith only [he] : P.tailSum h+2*H≤3*H)
    (sub_nonneg.mpr hd)
  nlinarith only [hg,hmul]

end ProphetSecretary.Model
