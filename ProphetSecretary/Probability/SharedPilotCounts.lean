import ProphetSecretary.Probability.IndicatorSampleTails

/-!
# Count bounds for the shared pilot

The scale rank is the ceiling of one two-hundred-and-fifty-sixth of the
number of pilot rounds. The same bounds apply to arbitrary measurable
sample events, with atoms retained.
-/

open MeasureTheory Set
open scoped BigOperators

namespace ProphetSecretary.Probability

/-- A small-probability event reaches the pilot scale rank only rarely. -/
theorem sharedPilot_count_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set ℝ} (hA : MeasurableSet A) (m r : ℕ)
    (hr : (m : ℝ)/256≤(r : ℝ)) (hp : μ.real A≤1/512) :
    (Measure.pi (fun _ : Fin m => μ)).real {a | r≤sampleEventCount A a}≤Real.exp (-(m:ℝ)/8192) := by
  let ν := indicatorSampleLaw μ A
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (sampleEventIndicator_measurable hA).aemeasurable
  have hMean : (∑ _i : Fin m, ∫ x, x ∂ν)≤(m:ℝ)/512 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [integral_indicatorSampleLaw μ hA]
    exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)).trans_eq (by ring)
  have h := coordinateSum_upper_classifier_tail (fun _ : Fin m => ν)
    (fun _ => indicatorSampleLaw_unit μ hA) (show (0:ℝ)≤(m:ℝ)/512 by positivity) hMean
  calc
    _ = (Measure.pi (fun _ : Fin m => ν)).real {a | (r:ℝ)≤coordinateSum a} :=
      iid_count_ge_eq_indicator_sum μ hA m r
    _ ≤ (Measure.pi (fun _ : Fin m => ν)).real {a | 2*((m:ℝ)/512)≤coordinateSum a} :=
      measureReal_mono (fun _ ha => le_trans (by linarith only [hr] : 2*((m:ℝ)/512)≤(r:ℝ)) ha) (measure_ne_top _ _)
    _ ≤ Real.exp (-3*((m:ℝ)/512)/8) := h
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α:=ℝ) m])

/-- A sufficiently probable event falls short of the pilot scale rank
only rarely. -/
theorem sharedPilot_count_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set ℝ} (hA : MeasurableSet A) (m r : ℕ)
    (hr : (r:ℝ)≤(m:ℝ)/192) (hp : 1/128≤μ.real A) :
    (Measure.pi (fun _ : Fin m => μ)).real {a | sampleEventCount A a<r}≤Real.exp (-(m:ℝ)/8192) := by
  let ν := indicatorSampleLaw μ A
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (sampleEventIndicator_measurable hA).aemeasurable
  have hMean : 3*((m:ℝ)/384)≤∑ _i : Fin m, ∫ x, x ∂ν := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [integral_indicatorSampleLaw μ hA]
    exact (by ring : 3*((m:ℝ)/384)=(m:ℝ)*(1/128)).le.trans
      (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m))
  have h := coordinateSum_lower_classifier_tail (fun _ : Fin m => ν)
    (fun _ => indicatorSampleLaw_unit μ hA) (show (0:ℝ)≤(m:ℝ)/384 by positivity) hMean
  calc
    _ ≤ (Measure.pi (fun _ : Fin m => μ)).real {a | sampleEventCount A a≤r} :=
      measureReal_mono (fun _ ha => (show sampleEventCount A _<r from ha).le) (measure_ne_top _ _)
    _ = (Measure.pi (fun _ : Fin m => ν)).real {a | coordinateSum a≤(r:ℝ)} :=
      iid_count_le_eq_indicator_sum μ hA m r
    _ ≤ (Measure.pi (fun _ : Fin m => ν)).real {a | coordinateSum a≤2*((m:ℝ)/384)} :=
      measureReal_mono (fun _ ha => le_trans ha (by linarith only [hr] : (r:ℝ)≤2*((m:ℝ)/384))) (measure_ne_top _ _)
    _ ≤ Real.exp (-((m:ℝ)/384)/6) := by simpa only [div_div,neg_div] using h
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α:=ℝ) m])

end ProphetSecretary.Probability
