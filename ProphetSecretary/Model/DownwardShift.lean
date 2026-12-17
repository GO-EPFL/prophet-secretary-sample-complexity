import ProphetSecretary.Model.ValueShiftComparison

/-!
# Moment and support control under nonnegative shifts

Displaying the positive part of a downward shift cannot increase the
cap, total first moment or expected count of positive values.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma valueShift_le_self {d : Fin n → ℝ → ℝ} (hd : ∀ i x,0≤d i x) (i : Fin n) {x : ℝ}
    (hx : 0≤x) : valueShift d i x≤x := max_le hx (sub_le_self _ (hd i x))

lemma Instance.shifted_cap (P : Instance n) {H : ℝ} (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (d : Fin n → ℝ → ℝ) (hd : ∀ i,Measurable (d i)) (hn : ∀ i x,0≤d i x) :
    ∀ i,∀ᵐ x ∂(P.shifted d hd).law i,x≤H := by
  intro i
  apply (ae_map_iff (measurable_valueShift d hd i).aemeasurable measurableSet_Iic).mpr
  filter_upwards [P.nonnegative i,hcap i] with x hx hH
  exact (valueShift_le_self hn i hx).trans hH

lemma Instance.shifted_totalFirstMoment_le (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (d : Fin n → ℝ → ℝ) (hd : ∀ i,Measurable (d i)) (hn : ∀ i x,0≤d i x) :
    (P.shifted d hd).totalFirstMoment≤P.totalFirstMoment := by
  apply Finset.sum_le_sum
  intro i _
  have hi := P.integrable_maximum_iff.mp hP i
  have hm : MeasurePreserving (valueShift d i) (P.law i) ((P.shifted d hd).law i) :=
    ⟨(measurable_valueShift d hd i),rfl⟩
  have hI : Integrable (valueShift d i) (P.law i) := by
    apply hi.mono' (measurable_valueShift d hd i).aestronglyMeasurable
    filter_upwards [P.nonnegative i] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact valueShift_le_self hn i hx
  have hMean := integral_mono_ae hI hi ((P.nonnegative i).mono (fun x hx => valueShift_le_self hn i hx))
  have he := hm.hasLaw.integral_comp (measurable_id : Measurable (fun x : ℝ => x)).aestronglyMeasurable
  exact he.symm.le.trans hMean

lemma Instance.shifted_positiveCount_le (P : Instance n)
    (d : Fin n → ℝ → ℝ) (hd : ∀ i,Measurable (d i)) (hn : ∀ i x,0≤d i x) :
    (P.shifted d hd).positiveCount≤P.positiveCount := by
  unfold Instance.positiveCount Instance.tailCount
  apply Finset.sum_le_sum
  intro i _
  change (((P.law i).map (valueShift d i)).real (Ioi 0))≤(P.law i).real (Ioi 0)
  rw [map_measureReal_apply (measurable_valueShift d hd i) measurableSet_Ioi]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have h : 0<x-d i x := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
  have he := hn i x
  change 0<x
  linarith only [h,he]

end ProphetSecretary.Model
