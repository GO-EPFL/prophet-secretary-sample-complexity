import ProphetSecretary.Probability.OrderedDurationIndex
import ProphetSecretary.Probability.CategoricalCDFPoint
import ProphetSecretary.Probability.CountedOrderStatistic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Discrete validation and policy selection

The rank is the ceiling of the target times the number of validation
profiles. Sorting retains repeated categories. The output is the policy
immediately below the selected category, with the first policy used at
category zero and the last policy used at the final sentinel.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Probability
variable {J m : ℕ}

noncomputable def validationQuantileRank (m : ℕ) (ρ : ℝ) : ℕ := Nat.ceil ((m:ℝ)*ρ)

def validationDescendingPosition (m r : ℕ) (hm : 0<m) : Fin m :=
  ⟨min (m-1) (m-r),lt_of_le_of_lt (min_le_left _ _) (by omega)⟩

noncomputable def countedDiscreteValidation (c : Fin m → Fin (J+2)) (ρ : ℝ) : Fin (J+2) × ℕ :=
  if hm : 0<m then countedOrderStatistic (validationDescendingPosition m (validationQuantileRank m ρ) hm) c
  else (0,1)

noncomputable def discreteSelectedCategory (c : Fin m → Fin (J+2)) (ρ : ℝ) : Fin (J+2) :=
  (countedDiscreteValidation c ρ).1

def validationPolicyIndex (j : Fin (J+2)) : Fin (J+1) := ⟨j.val-1,by have hj := j.isLt; omega⟩

noncomputable def discreteSelectedPolicyIndex (c : Fin m → Fin (J+2)) (ρ : ℝ) : Fin (J+1) :=
  validationPolicyIndex (discreteSelectedCategory c ρ)

lemma validationQuantileRank_bounds (hm : 0<m) {ρ : ℝ} (hρ : ρ∈Ioc (0:ℝ) 1) :
    0<validationQuantileRank m ρ ∧ validationQuantileRank m ρ≤m := by
  constructor
  · exact Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hm) hρ.1)
  · exact Nat.ceil_le.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hρ.2 (Nat.cast_nonneg m))

lemma validationDescendingPosition_eq (hm : 0<m) {r : ℕ} (hr0 : 0<r) (hrm : r≤m) :
    (validationDescendingPosition m r hm).val=m-r := by
  exact min_eq_right (by omega)

/-- This is the ceiling-rank smallest category, expressed using the
checked descending order statistic. -/
lemma discreteSelectedCategory_eq (hm : 0<m) {ρ : ℝ} (hρ : ρ∈Ioc (0:ℝ) 1)
    (c : Fin m → Fin (J+2)) :
    discreteSelectedCategory c ρ=sampleOrderStatistic (m+1-validationQuantileRank m ρ)
      (by have h := validationQuantileRank_bounds hm hρ; omega)
      (by have h := validationQuantileRank_bounds hm hρ; simp only [Fintype.card_fin]; omega) c := by
  have hr := validationQuantileRank_bounds hm hρ
  rw [discreteSelectedCategory,countedDiscreteValidation,dif_pos hm,countedOrderStatistic_value]
  simp only [validationDescendingPosition_eq hm hr.1 hr.2]
  congr 1
  omega

lemma countedDiscreteValidation_work (c : Fin m → Fin (J+2)) (ρ : ℝ) :
    (countedDiscreteValidation c ρ).2≤8*(m+1)^2 := by
  unfold countedDiscreteValidation
  split_ifs with hm
  · exact countedOrderStatistic_work _ _
  · have hm0 : m=0 := by omega
    norm_num [hm0]

lemma measurable_discreteSelectedCategory :
    Measurable (fun p : (Fin m → Fin (J+2)) × ℝ => discreteSelectedCategory p.1 p.2) := by
  by_cases hm : 0<m
  · have hSort : Measurable (fun p : Fin m × (Fin m → Fin (J+2)) => (countedOrderStatistic p.1 p.2).1) := by
      apply measurable_from_prod_countable_right
      intro k
      simpa only [countedOrderStatistic_value] using
        (measurable_sampleOrderStatistic (α := Fin (J+2)) (k.val+1) (by omega) (by simp))
    have hRank : Measurable (fun p : (Fin m → Fin (J+2)) × ℝ => validationQuantileRank m p.2) :=
      (measurable_const.mul measurable_snd).nat_ceil
    have hPosition := (measurable_of_countable (fun r => validationDescendingPosition m r hm)).comp hRank
    have h := hSort.comp (hPosition.prodMk measurable_fst)
    simpa only [discreteSelectedCategory,countedDiscreteValidation,dif_pos hm,Function.comp_def] using h
  · simpa only [discreteSelectedCategory,countedDiscreteValidation,dif_neg hm] using
      (measurable_const : Measurable (fun _ : (Fin m → Fin (J+2)) × ℝ => (0:Fin (J+2))))

lemma measurable_discreteSelectedPolicyIndex :
    Measurable (fun p : (Fin m → Fin (J+2)) × ℝ => discreteSelectedPolicyIndex p.1 p.2) :=
  (measurable_of_finite validationPolicyIndex).comp measurable_discreteSelectedCategory

@[simp] lemma validationPolicyIndex_zero : validationPolicyIndex (0:Fin (J+2))=0 := by
  apply Fin.ext
  simp [validationPolicyIndex]

@[simp] lemma validationPolicyIndex_last : validationPolicyIndex (Fin.last (J+1))=Fin.last J := by
  apply Fin.ext
  simp [validationPolicyIndex]

/-- For the auxiliary analysis points, the same selected rank lies in
the population-CDF interval of the actually selected category. -/
theorem discreteValidation_auxiliary_interval (μ : Measure (Fin (J+2))) [IsProbabilityMeasure μ]
    (hm : 0<m) {ρ : ℝ} (hρ : ρ∈Ioc (0:ℝ) 1)
    (z : Fin m → Fin (J+2) × ℝ) (hz : ∀ i,(z i).2∈Icc (0:ℝ) 1) :
    sampleOrderStatistic (m+1-validationQuantileRank m ρ)
      (by have h := validationQuantileRank_bounds hm hρ; omega)
      (by have h := validationQuantileRank_bounds hm hρ; simp only [Fintype.card_fin]; omega)
      (fun i => categoricalCDFPoint μ (z i))∈Icc
      (μ.real (Iio (discreteSelectedCategory (fun i => (z i).1) ρ)))
      (μ.real (Iic (discreteSelectedCategory (fun i => (z i).1) ρ))) := by
  rw [discreteSelectedCategory_eq hm hρ]
  exact categoricalCDFPoints_rank_interval μ _ _ _ z hz

end ProphetSecretary.Statistics.Calibration
