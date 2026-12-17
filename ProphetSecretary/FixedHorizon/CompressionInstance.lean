import ProphetSecretary.FixedHorizon.Compression
import ProphetSecretary.Model.Instance

/-!
A product of group maxima. Empty groups have value zero.
The joint maximum has exactly the original distribution, and each
new marginal mean is bounded by the load of its group.
-/

open MeasureTheory Set
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n m : ℕ}

noncomputable def blockMaximum (g : Fin n → Fin m) (j : Fin m) (x : Fin n → ℝ) : ℝ :=
  Instance.maximum (fun i => if g i = j then x i else 0)

lemma measurable_blockMaximum (g : Fin n → Fin m) (j : Fin m) :
    Measurable (blockMaximum g j) := by
  apply Instance.measurable_maximum.comp
  apply measurable_pi_lambda
  intro i
  by_cases hi : g i = j
  · simpa only [hi, if_true] using (measurable_pi_apply i (X := fun _ => ℝ))
  · simpa only [if_neg hi] using (measurable_const (a := (0 : ℝ)) :
      Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))

lemma blockMaximum_le_iff (g : Fin n → Fin m) (j : Fin m) (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    blockMaximum g j x ≤ t ↔ ∀ i, g i = j → x i ≤ t := by
  constructor
  · intro hx i hi
    have h := Instance.le_maximum (fun k => if g k = j then x k else 0) i
    simpa only [if_pos hi] using h.trans hx
  · intro hx
    apply Instance.maximum_le _ ht
    intro i
    split
    · next hi => exact hx i hi
    · exact ht

/-- All maxima are given independent clocks by the original model. -/
noncomputable def compressed (P : Instance n) (g : Fin n → Fin m) : Instance m where
  law j := P.valuesLaw.map (blockMaximum g j)
  probability j := Measure.isProbabilityMeasure_map (measurable_blockMaximum g j).aemeasurable
  nonnegative j := by
    apply (ae_map_iff (measurable_blockMaximum g j).aemeasurable measurableSet_Ici).mpr
    exact Filter.Eventually.of_forall fun _ => Instance.maximum_nonnegative _

lemma compressed_bounded (P : Instance n) (g : Fin n → Fin m)
    {H : ℝ} (hH : 0 ≤ H) (h : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H) :
    ∀ j, ∀ᵐ x ∂(compressed P g).law j, x ≤ H := by
  intro j
  apply (ae_map_iff (measurable_blockMaximum g j).aemeasurable measurableSet_Iic).mpr
  have hall : ∀ᵐ x ∂P.valuesLaw, ∀ i, x i ≤ H :=
    ae_all_iff.mpr fun i => (measurePreserving_eval P.law i).quasiMeasurePreserving.ae (h i)
  filter_upwards [hall] with x hx
  exact (blockMaximum_le_iff g j x hH).mpr (fun i _ => hx i)

lemma maximum_cdf (P : Instance n) {t : ℝ} (ht : 0 ≤ t) :
    P.valuesLaw.map Instance.maximum (Iic t) = ∏ i, P.law i (Iic t) := by
  rw [Measure.map_apply Instance.measurable_maximum measurableSet_Iic]
  have hset : Instance.maximum ⁻¹' Iic t =
      Set.univ.pi (fun _ : Fin n => Iic t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx i => (Instance.le_maximum x i).trans hx, Instance.maximum_le x ht⟩
  rw [hset]
  exact Measure.pi_pi P.law _

lemma compressed_cdf (P : Instance n) (g : Fin n → Fin m) (j : Fin m)
    {t : ℝ} (ht : 0 ≤ t) :
    (compressed P g).law j (Iic t) = ∏ i ∈ block g j, P.law i (Iic t) := by
  change P.valuesLaw.map (blockMaximum g j) (Iic t) = _
  rw [Measure.map_apply (measurable_blockMaximum g j) measurableSet_Iic]
  have hset : blockMaximum g j ⁻¹' Iic t =
      Set.univ.pi (fun i => if g i = j then Iic t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, blockMaximum_le_iff g j x ht,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    apply forall_congr'
    intro i
    by_cases hi : g i = j <;> simp [hi]
  rw [hset, Instance.valuesLaw, Measure.pi_pi, block, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : g i = j <;> simp [hi]

theorem compressed_maximum_law (P : Instance n) (g : Fin n → Fin m) :
    (compressed P g).valuesLaw.map Instance.maximum = P.valuesLaw.map Instance.maximum := by
  haveI : IsProbabilityMeasure ((compressed P g).valuesLaw.map Instance.maximum) :=
    Measure.isProbabilityMeasure_map Instance.measurable_maximum.aemeasurable
  apply Measure.ext_of_Iic
  intro t
  by_cases ht : 0 ≤ t
  · rw [maximum_cdf _ ht, maximum_cdf _ ht]
    simp_rw [compressed_cdf P g _ ht]
    exact Finset.prod_fiberwise Finset.univ g (fun i => P.law i (Iic t))
  · have hempty {k : ℕ} : (@Instance.maximum k) ⁻¹' Iic t = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact ht ((Instance.maximum_nonnegative x).trans hx)
    rw [Measure.map_apply Instance.measurable_maximum measurableSet_Iic,
      Measure.map_apply Instance.measurable_maximum measurableSet_Iic, hempty, hempty,
      measure_empty, measure_empty]

theorem compressed_expectedMaximum (P : Instance n) (g : Fin n → Fin m) :
    (compressed P g).expectedMaximum = P.expectedMaximum := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) (compressed_maximum_law P g)
  change (∫ x, id x ∂(compressed P g).valuesLaw.map Instance.maximum) =
    ∫ x, id x ∂P.valuesLaw.map Instance.maximum at h
  rw [integral_map Instance.measurable_maximum.aemeasurable aestronglyMeasurable_id,
    integral_map Instance.measurable_maximum.aemeasurable aestronglyMeasurable_id] at h
  exact h

noncomputable def marginalMeans (P : Instance n) (i : Fin n) : ℝ := ∫ x, x ∂P.law i

lemma marginalMeans_nonneg (P : Instance n) (i : Fin n) : 0 ≤ marginalMeans P i :=
  integral_nonneg_of_ae (P.nonnegative i)

lemma compressed_mean_le (P : Instance n) (g : Fin n → Fin m)
    (hP : Integrable Instance.maximum P.valuesLaw) (j : Fin m) :
    marginalMeans (compressed P g) j ≤ load (marginalMeans P) g j := by
  have hi := P.integrable_maximum_iff.mp hP
  have hsum : Integrable (fun x : Fin n → ℝ => ∑ i ∈ block g j, x i) P.valuesLaw :=
    integrable_finsetSum _ (fun i _ => P.integrable_coordinate hi i)
  have hle : ∀ᵐ x ∂P.valuesLaw, blockMaximum g j x ≤ ∑ i ∈ block g j, x i := by
    filter_upwards [P.ae_nonnegative] with x hx
    apply (blockMaximum_le_iff g j x (Finset.sum_nonneg (fun i _ => hx i))).mpr
    intro i hi'
    exact Finset.single_le_sum (fun i _ => hx i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩)
  have hmax : Integrable (blockMaximum g j) P.valuesLaw := by
    apply hsum.mono' (measurable_blockMaximum g j).aestronglyMeasurable
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ blockMaximum g j x from
      Instance.maximum_nonnegative _)]
    exact hx
  change (∫ x, id x ∂P.valuesLaw.map (blockMaximum g j)) ≤ _
  rw [integral_map (measurable_blockMaximum g j).aemeasurable aestronglyMeasurable_id]
  apply (integral_mono_ae hmax hsum hle).trans_eq
  rw [integral_finsetSum _ (fun i _ => P.integrable_coordinate hi i)]
  exact Finset.sum_congr rfl (fun i _ => P.integral_coordinate i)

theorem compressed_totalFirstMoment_le (P : Instance n) (g : Fin n → Fin m)
    (hP : Integrable Instance.maximum P.valuesLaw) :
    (compressed P g).totalFirstMoment ≤ P.totalFirstMoment :=
  (Finset.sum_le_sum (fun j _ => compressed_mean_le P g hP j)).trans_eq
    (sum_load (marginalMeans P) g)

theorem exists_compressed_instance (P : Instance n) (hm : 0 < m)
    (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    ∃ g : Fin n → Fin m, (compressed P g).expectedMaximum = P.expectedMaximum ∧
      (compressed P g).totalFirstMoment ≤ P.totalFirstMoment ∧
      (∀ j, ∀ᵐ x ∂(compressed P g).law j, x ≤ 1) ∧
      (∑ j, mergeCost (marginalMeans P) g j) ≤ 2 * P.totalFirstMoment^2 / m := by
  obtain ⟨g, hg⟩ := exists_balanced_groups (marginalMeans_nonneg P) hm
  exact ⟨g, compressed_expectedMaximum P g,
    compressed_totalFirstMoment_le P g (P.integrable_maximum_of_bounded hP),
    compressed_bounded P g zero_le_one hP, total_mergeCost_le (marginalMeans_nonneg P) hm hg⟩

end ProphetSecretary.FixedHorizon
