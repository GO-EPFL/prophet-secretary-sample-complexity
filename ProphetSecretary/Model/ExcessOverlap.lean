import ProphetSecretary.Model.ProphetWinner
import ProphetSecretary.Model.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw

/-!
# Squared means from excess overlap

Leave-one-out maxima are independent of the omitted coordinate. Their pairwise
overlap is bounded by twice the difference between the sum and the maximum.
-/
open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def maximumWithout (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  Instance.maximum (Function.update x i 0)

lemma measurable_maximumWithout (i : Fin n) : Measurable (@maximumWithout n i) :=
  Instance.measurable_maximum.comp (measurable_eraseCoordinate i 0)

lemma maximumWithout_le_maximum (i : Fin n) (x : Fin n → ℝ) :
    maximumWithout i x≤Instance.maximum x := by
  apply Instance.maximum_le _ (Instance.maximum_nonnegative x)
  intro j
  by_cases h : j=i
  · simpa only [h,Function.update_self] using Instance.maximum_nonnegative x
  · simpa only [Function.update_of_ne h] using Instance.le_maximum x j

lemma maximum_le_coordinate_add_maximumWithout (i : Fin n) (x : Fin n → ℝ)
    (hx : ∀ j,0≤x j) : Instance.maximum x≤x i+maximumWithout i x := by
  apply Instance.maximum_le _ (add_nonneg (hx i) (Instance.maximum_nonnegative _))
  intro j
  by_cases h : j=i
  · subst j
    exact le_add_of_nonneg_right (Instance.maximum_nonnegative _)
  · have hle := Instance.le_maximum (Function.update x i 0) j
    rw [Function.update_of_ne h] at hle
    exact hle.trans (le_add_of_nonneg_left (hx i))

lemma sum_min_maximumWithout_le (x : Fin n → ℝ) (hx : ∀ i,0≤x i) :
    (∑ i,min (x i) (maximumWithout i x))≤2*((∑ i,x i)-Instance.maximum x) := by
  by_cases hpos : 0<Instance.maximum x
  · obtain ⟨i,hi⟩ := exists_prophetWins hpos
    have hother : ∀ j∈Finset.univ.erase i,min (x j) (maximumWithout j x)=x j := by
      intro j hj
      have hji : j≠i := (Finset.mem_erase.mp hj).1
      have hle := Instance.le_maximum (Function.update x j 0) i
      rw [Function.update_of_ne hji.symm] at hle
      exact min_eq_left ((Instance.le_maximum x j).trans (hi.2.1 ▸ hle))
    have hsum := Finset.sum_erase_add (s:=Finset.univ) x (Finset.mem_univ i)
    have hmins := Finset.sum_erase_add (s:=Finset.univ)
      (fun j => min (x j) (maximumWithout j x)) (Finset.mem_univ i)
    have he : (∑ j∈Finset.univ.erase i,min (x j) (maximumWithout j x))=
        ∑ j∈Finset.univ.erase i,x j := Finset.sum_congr rfl hother
    rw [he] at hmins
    have hmax : maximumWithout i x≤∑ j∈Finset.univ.erase i,x j := by
      apply Instance.maximum_le _ (Finset.sum_nonneg fun j _ => hx j)
      intro j
      by_cases h : j=i
      · simp only [h,Function.update_self]
        exact Finset.sum_nonneg fun j _ => hx j
      · rw [Function.update_of_ne h]
        exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
    linarith only [hmins,hsum,hmax,min_le_right (x i) (maximumWithout i x),hi.2.1]
  · have hm : Instance.maximum x=0 := le_antisymm (le_of_not_gt hpos) (Instance.maximum_nonnegative x)
    have hzero : ∀ i,x i=0 := fun i => le_antisymm (hm ▸ Instance.le_maximum x i) (hx i)
    simp only [hzero,Finset.sum_const_zero,hm,sub_self,mul_zero]
    exact Finset.sum_nonpos fun i _ => min_le_left 0 _

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.integrable_maximumWithout (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (i : Fin n) :
    Integrable (maximumWithout i) P.valuesLaw := by
  apply hP.mono' (measurable_maximumWithout i).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤maximumWithout i x from Instance.maximum_nonnegative _)]
    exact maximumWithout_le_maximum i x

lemma Instance.maximumWithout_independent (P : Instance n) (i : Fin n) :
    IndepFun (maximumWithout i) (fun x : Fin n → ℝ => x i) P.valuesLaw :=
  erasedFunctional_independent P.law i 0 Instance.maximum Instance.measurable_maximum

lemma Instance.integral_maximumWithout_lower (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (i : Fin n) :
    P.expectedMaximum-(∫ x,x ∂P.law i)≤∫ x,maximumWithout i x ∂P.valuesLaw := by
  have h := integral_mono_ae hP ((P.integrable_coordinate_of_maximum hP i).add
    (P.integrable_maximumWithout hP i)) (P.ae_nonnegative.mono fun x hx =>
      maximum_le_coordinate_add_maximumWithout i x hx)
  simp only [Pi.add_apply] at h
  rw [integral_add (P.integrable_coordinate_of_maximum hP i)
    (P.integrable_maximumWithout hP i),P.integral_coordinate i] at h
  change P.expectedMaximum≤(∫ x,x ∂P.law i)+(∫ x,maximumWithout i x ∂P.valuesLaw) at h
  linarith only [h]

/-- The squared marginal means retain the total excess after accounting for
simultaneous positive values. -/
theorem Instance.sum_squared_means_ge_overlap (P : Instance n) {H : ℝ}
    (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H) :
    P.totalFirstMoment^2-(P.totalFirstMoment+2*H)*
      (P.totalFirstMoment-P.expectedMaximum)≤∑ i,(∫ x,x ∂P.law i)^2 := by
  have hP := P.integrable_maximum_of_bounded hcap
  let e (i : Fin n) := ∫ x,x ∂P.law i
  let m (i : Fin n) := ∫ x,maximumWithout i x ∂P.valuesLaw
  let a (i : Fin n) := ∫ x,min (x i) (maximumWithout i x) ∂P.valuesLaw
  have he0 (i : Fin n) : 0≤e i := integral_nonneg_of_ae (P.nonnegative i)
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ => min (x i) (maximumWithout i x)) P.valuesLaw :=
    (P.integrable_coordinate_of_maximum hP i).inf (P.integrable_maximumWithout hP i)
  have hpoint : ∀ᵐ x ∂P.valuesLaw,∀ i,x i*maximumWithout i x≤H*min (x i) (maximumWithout i x) := by
    have hc : ∀ᵐ x ∂P.valuesLaw,∀ i,x i≤H := ae_all_iff.mpr fun i =>
      (measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hcap i)
    filter_upwards [P.ae_nonnegative,hc] with x hx hc
    intro i
    have hm0 : 0≤maximumWithout i x := Instance.maximum_nonnegative _
    have hmH : maximumWithout i x≤H := Instance.maximum_le _ hH fun j => by
      by_cases hj : j=i
      · simpa only [hj,Function.update_self] using hH
      · simpa only [Function.update_of_ne hj] using hc j
    rcases le_total (x i) (maximumWithout i x) with h | h
    · rw [min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left hmH (hx i)]
    · rw [min_eq_right h]
      exact mul_le_mul_of_nonneg_right (hc i) hm0
  have hb (i : Fin n) : e i*(P.expectedMaximum-e i)≤H*a i := by
    have hInd := (P.maximumWithout_independent i).symm
    have hp := hInd.integrable_mul (P.integrable_coordinate_of_maximum hP i)
      (P.integrable_maximumWithout hP i)
    have h := integral_mono_ae hp ((hi i).const_mul H) (hpoint.mono fun _ h => h i)
    rw [hInd.integral_mul_eq_mul_integral (P.integrable_coordinate_of_maximum hP i).aestronglyMeasurable
      (P.integrable_maximumWithout hP i).aestronglyMeasurable,P.integral_coordinate i,integral_const_mul] at h
    exact (mul_le_mul_of_nonneg_left (P.integral_maximumWithout_lower hP i) (he0 i)).trans h
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hb i)
  have hsumA : (∑ i,a i)≤2*(P.totalFirstMoment-P.expectedMaximum) := by
    have h := integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
      (((integrable_finsetSum _ (fun i _ => P.integrable_coordinate_of_maximum hP i)).sub hP).const_mul 2)
      (P.ae_nonnegative.mono fun x hx => sum_min_maximumWithout_le x hx)
    simp only [Pi.sub_apply] at h
    rw [integral_finsetSum _ (fun i _ => hi i),integral_const_mul,
      integral_sub (integrable_finsetSum _ (fun i _ => P.integrable_coordinate_of_maximum hP i)) hP,
      integral_finsetSum _ (fun i _ => P.integrable_coordinate_of_maximum hP i)] at h
    simp only [P.integral_coordinate] at h
    exact h
  have hsumB : (∑ i,e i*(P.expectedMaximum-e i))=
      P.expectedMaximum*P.totalFirstMoment-∑ i,e i^2 := by
    simp only [mul_sub,← sq,Finset.sum_sub_distrib,← Finset.sum_mul]
    dsimp only [Instance.totalFirstMoment,e]
    ring
  rw [hsumB,← Finset.mul_sum] at hsum
  have hmult := mul_le_mul_of_nonneg_left hsumA hH
  change _≤∑ i,e i^2
  nlinarith only [hsum,hmult]

end ProphetSecretary.Model
