import ProphetSecretary.Probability.TaggedCDFUniform

/-!
# Randomizing the jumps of an arbitrary real CDF

An independent uniform tag fills the interval between the strict and
closed CDF values at each atom. The resulting variable is uniform.
This supplies the auxiliary within-category points in calibration;
these points are used only for the analysis.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.Probability

noncomputable def randomizedCDF (μ : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  μ.real (Iio z.1)+z.2*μ.real {z.1}

noncomputable def independentTaggedLaw (μ : Measure ℝ) : Measure TaggedValue :=
  (μ.prod Model.Instance.uniformClock).map toLex

instance independentTaggedLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (independentTaggedLaw μ) :=
  Measure.isProbabilityMeasure_map measurable_toTaggedValue.aemeasurable

lemma independentTaggedLaw_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x u : ℝ)
    (hu : u∈Icc (0:ℝ) 1) :
    orderCDF (independentTaggedLaw μ) (toLex (x,u))=randomizedCDF μ (x,u) := by
  rw [orderCDF,independentTaggedLaw,map_measureReal_apply measurable_toTaggedValue (by
    exact measurableSet_taggedValue_le.preimage (measurable_id.prodMk measurable_const))]
  have hSet : (toLex : ℝ × ℝ → TaggedValue) ⁻¹' Iic (toLex (x,u))=
      (Iio x×ˢSet.univ)∪({x}×ˢIic u) := by
    ext z
    change (toLex z : TaggedValue)≤toLex (x,u) ↔ _
    rw [Prod.Lex.le_iff]
    simp only [Set.mem_union,Set.mem_prod,Set.mem_Iio,Set.mem_univ,and_true,Set.mem_singleton_iff,Set.mem_Iic]
    rfl
  have hDisj : Disjoint (Iio x×ˢ(Set.univ : Set ℝ)) ({x}×ˢIic u) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨hz,_⟩ ⟨he,_⟩
    exact (ne_of_lt hz) (Set.mem_singleton_iff.mp he)
  rw [hSet,measureReal_union hDisj ((measurableSet_singleton x).prod measurableSet_Iic)]
  have hRect : (μ.prod Model.Instance.uniformClock).real (Iio x×ˢ(Set.univ : Set ℝ))+
      (μ.prod Model.Instance.uniformClock).real ({x}×ˢIic u)=
      μ.real (Iio x)+μ.real {x}*Model.Instance.uniformClock.real (Iic u) := by
    simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul,measure_univ,mul_one]
  rw [hRect,uniformClock_lowerCDF,min_eq_left hu.2,max_eq_left hu.1]
  exact congrArg (μ.real (Iio x)+·) (mul_comm _ _)

lemma independentTaggedLaw_tag_mem_open (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂independentTaggedLaw μ,(ofLex z).2∈Ioo (0:ℝ) 1 := by
  have hm : MeasurableSet {z : TaggedValue | (ofLex z).2∈Ioo (0:ℝ) 1} :=
    measurableSet_Ioo.preimage (measurable_snd.comp measurable_ofTaggedValue)
  apply (ae_map_iff measurable_toTaggedValue.aemeasurable hm).mpr
  exact measurePreserving_snd.quasiMeasurePreserving.ae uniformClock_mem_open_unit

lemma independentTaggedLaw_vertical_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ContinuousOn (fun u : ℝ => orderCDF (independentTaggedLaw μ) (toLex (x,u))) (Icc (0:ℝ) 1) := by
  have hF : Continuous (fun u : ℝ => μ.real (Iio x)+u*μ.real {x}) :=
    continuous_const.add (continuous_id.mul_const _)
  exact hF.continuousOn.congr (fun u hu => independentTaggedLaw_cdf μ x u hu)

/-- The randomized CDF has exactly the uniform law. Independence of the
tag is supplied by the product measure. -/
theorem randomizedCDF_measurePreserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (randomizedCDF μ) (μ.prod Model.Instance.uniformClock) Model.Instance.uniformClock := by
  have hTag := tagged_orderCDF_uniform (independentTaggedLaw μ)
    (independentTaggedLaw_tag_mem_open μ) (independentTaggedLaw_vertical_continuous μ)
  have hMap : MeasurePreserving (toLex : ℝ × ℝ → TaggedValue)
      (μ.prod Model.Instance.uniformClock) (independentTaggedLaw μ) := ⟨measurable_toTaggedValue,rfl⟩
  have hMP := hTag.comp hMap
  have hEq : (fun z : ℝ × ℝ => orderCDF (independentTaggedLaw μ) (toLex z))=ᵐ[μ.prod Model.Instance.uniformClock]
      randomizedCDF μ := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae uniformClock_mem_open_unit] with z hz
    exact independentTaggedLaw_cdf μ z.1 z.2 ⟨hz.1.le,hz.2.le⟩
  have hm : Measurable (randomizedCDF μ) := by
    have hCDF : Measurable (fun x : ℝ => μ.real (Iio x)) :=
      (show Monotone (fun x : ℝ => μ.real (Iio x)) from
        fun _ _ hab => measureReal_mono (fun _ hx => lt_of_lt_of_le hx hab)).measurable
    have hClosed := measurable_orderCDF μ (measurableSet_le measurable_fst measurable_snd)
    have hAtom : Measurable (fun x : ℝ => μ.real {x}) := by
      have he (x : ℝ) : μ.real {x}=orderCDF μ x-μ.real (Iio x) := by
        have hU : Iic x=Iio x∪{x} := by ext y; simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_singleton_iff,le_iff_lt_or_eq]
        have hd : Disjoint (Iio x) {x} := by simp
        rw [orderCDF,hU,measureReal_union hd (measurableSet_singleton x)]
        ring
      simp_rw [he]
      exact hClosed.sub hCDF
    exact (hCDF.comp measurable_fst).add (measurable_snd.mul (hAtom.comp measurable_fst))
  exact ⟨hm,by rw [← Measure.map_congr hEq]; exact hMP.map_eq⟩

lemma real_closedCDF_eq_strict_add_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iic x)=μ.real (Iio x)+μ.real {x} := by
  have hSet : Iic x=Iio x∪{x} := by
    ext y
    simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_singleton_iff,le_iff_lt_or_eq]
  rw [hSet]
  exact measureReal_union (by simp : Disjoint (Iio x) {x}) (measurableSet_singleton x)

lemma randomizedCDF_mem_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) {u : ℝ}
    (hu : u∈Icc (0:ℝ) 1) : randomizedCDF μ (x,u)∈Icc (μ.real (Iio x)) (μ.real (Iic x)) := by
  rw [real_closedCDF_eq_strict_add_atom]
  dsimp [randomizedCDF]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hu.1 measureReal_nonneg)
  · have hm := mul_le_mul_of_nonneg_right hu.2 (measureReal_nonneg (μ := μ) (s := {x}))
    linarith only [hm]

end ProphetSecretary.Probability
