import ProphetSecretary.Probability.RandomizedCDF
import ProphetSecretary.Probability.OrderStatisticBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Auxiliary uniform points for categorical validation

A fresh tag spreads a recorded category across its CDF jump. Product
sampling gives independent uniform points. Sorting these points leaves
the selected point inside the jump of the selected category, including
repeated categories and categories of zero probability.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Probability
variable {N : ℕ}

noncomputable def categoricalRealLaw (μ : Measure (Fin N)) : Measure ℝ :=
  μ.map (fun i => (i.val:ℝ))

instance categoricalRealLaw_probability (μ : Measure (Fin N)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (categoricalRealLaw μ) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite (fun i : Fin N => (i.val:ℝ))).aemeasurable

noncomputable def categoricalCDFPoint (μ : Measure (Fin N)) (z : Fin N × ℝ) : ℝ :=
  randomizedCDF (categoricalRealLaw μ) ((z.1.val:ℝ),z.2)

lemma categoricalRealLaw_open (μ : Measure (Fin N)) (i : Fin N) :
    (categoricalRealLaw μ).real (Iio (i.val:ℝ))=μ.real (Iio i) := by
  rw [categoricalRealLaw,map_measureReal_apply (measurable_of_finite _) measurableSet_Iio]
  congr 1
  ext j
  change (j.val:ℝ) < (i.val:ℝ) ↔ j.val < i.val
  exact Nat.cast_lt

lemma categoricalRealLaw_closed (μ : Measure (Fin N)) (i : Fin N) :
    (categoricalRealLaw μ).real (Iic (i.val:ℝ))=μ.real (Iic i) := by
  rw [categoricalRealLaw,map_measureReal_apply (measurable_of_finite _) measurableSet_Iic]
  congr 1
  ext j
  change (j.val:ℝ) ≤ (i.val:ℝ) ↔ j.val ≤ i.val
  exact Nat.cast_le

/-- The analysis uses an independent tag, without adding any information
to the learner or changing the selected online policy. -/
theorem categoricalCDFPoint_measurePreserving (μ : Measure (Fin N)) [IsProbabilityMeasure μ] :
    MeasurePreserving (categoricalCDFPoint μ) (μ.prod Model.Instance.uniformClock) Model.Instance.uniformClock := by
  have hCast : MeasurePreserving (fun i : Fin N => (i.val:ℝ)) μ (categoricalRealLaw μ) :=
    ⟨measurable_of_finite _,rfl⟩
  exact (randomizedCDF_measurePreserving (categoricalRealLaw μ)).comp
    (hCast.prod (MeasurePreserving.id Model.Instance.uniformClock))

lemma categoricalCDFPoint_mem (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    (i : Fin N) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    categoricalCDFPoint μ (i,u)∈Icc (μ.real (Iio i)) (μ.real (Iic i)) := by
  have h := randomizedCDF_mem_jump (categoricalRealLaw μ) (i.val:ℝ) hu
  rw [categoricalRealLaw_open,categoricalRealLaw_closed] at h
  exact h

/-- Each validation profile has its own independent auxiliary point. -/
theorem categoricalCDFPoints_measurePreserving (μ : Measure (Fin N)) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun z : Fin m → Fin N × ℝ => fun i => categoricalCDFPoint μ (z i))
      (Measure.pi (fun _ : Fin m => μ.prod Model.Instance.uniformClock)) (Model.Instance.clocksLaw m) :=
  measurePreserving_pi _ _ (fun _ => categoricalCDFPoint_measurePreserving μ)

/-- The same order-statistic rank is used for the recorded categories
and for the independent auxiliary points. -/
theorem categoricalCDFPoints_rank_interval (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (z : ι → Fin N × ℝ) (hz : ∀ i,(z i).2∈Icc (0:ℝ) 1) :
    sampleOrderStatistic r hr0 hrN (fun i => categoricalCDFPoint μ (z i))∈Icc
      (μ.real (Iio (sampleOrderStatistic r hr0 hrN (fun i => (z i).1))))
      (μ.real (Iic (sampleOrderStatistic r hr0 hrN (fun i => (z i).1)))) := by
  apply sampleOrderStatistic_interval r hr0 hrN (fun i => (z i).1)
    (fun i => categoricalCDFPoint μ (z i)) (fun j => μ.real (Iio j)) (fun j => μ.real (Iic j))
  · intro a b hab
    exact measureReal_mono (fun _ hx => lt_of_lt_of_le hx hab)
  · intro a b hab
    exact measureReal_mono (fun _ hx => le_trans hx hab)
  · exact fun i => categoricalCDFPoint_mem μ (z i).1 (hz i)

end ProphetSecretary.Probability
