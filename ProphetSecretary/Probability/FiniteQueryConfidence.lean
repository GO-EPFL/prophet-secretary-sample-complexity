import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Conditional confidence for finitely many fresh queries

Each query receives its own coordinate of an independent seed array.
An almost-sure confidence bound at each fixed data input integrates to
the actual data/seed law. The finite union bound then applies to all
queries without requiring independence of their failure events.
-/

open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace ProphetSecretary.Probability
variable {D S : Type*} [MeasurableSpace D] [MeasurableSpace S]

lemma product_event_probability_le (μ : Measure D) (ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (D × S)) (hE : MeasurableSet E) {p : ℝ}
    (hConf : ∀ᵐ d ∂μ,ν.real {s | (d,s)∈E}≤p) : (μ.prod ν).real E≤p := by
  have hI : Integrable (E.indicator (fun _ => (1:ℝ))) (μ.prod ν) := (integrable_const _).indicator hE
  have hMean : (μ.prod ν).real E=∫ d,(∫ s,E.indicator (fun _ => (1:ℝ)) (d,s) ∂ν) ∂μ := by
    calc
      _ = ∫ z,E.indicator (fun _ => (1:ℝ)) z ∂μ.prod ν := by exact (integral_indicator_one hE).symm
      _ = _ := integral_prod _ hI
  rw [hMean]
  have hBound := integral_mono_ae hI.integral_prod_left (integrable_const p) (by
    filter_upwards [hConf] with d hd
    have hs : MeasurableSet {s | (d,s)∈E} := hE.preimage (measurable_const.prodMk measurable_id)
    have hi : (∫ s,E.indicator (fun _ => (1:ℝ)) (d,s) ∂ν)=ν.real {s | (d,s)∈E} := by
      have hh := integral_indicator_one (μ := ν) hs
      change (∫ s,if (d,s)∈E then (1:ℝ) else 0 ∂ν)=ν.real {s | (d,s)∈E} at hh
      exact hh
    rw [hi]
    exact hd)
  simpa only [integral_const,probReal_univ,one_smul] using hBound

/-- A hard finite query array with an arbitrary random data input.
The confidence premise concerns fresh seeds at fixed data, not an
unjustified guarantee for a seed chosen after observing its output. -/
theorem finite_fresh_query_failure_probability_le {ι : Type*} [Fintype ι]
    (μ : Measure D) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : ι → Set (D × S)) (hE : ∀ i,MeasurableSet (E i)) (p : ι → ℝ)
    (hConf : ∀ i,∀ᵐ d ∂μ,ν.real {s | (d,s)∈E i}≤p i) :
    (μ.prod (Measure.pi (fun _ : ι => ν))).real {z | ∃ i,(z.1,z.2 i)∈E i}≤∑ i,p i := by
  let Q := Measure.pi (fun _ : ι => ν)
  have hEach (i : ι) : (μ.prod Q).real {z | (z.1,z.2 i)∈E i}≤p i := by
    have hMP := (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : ι => ν) i)
    have hEq : (μ.prod Q).real {z | (z.1,z.2 i)∈E i}=(μ.prod ν).real (E i) :=
      congrArg ENNReal.toReal (hMP.measure_preimage (hE i).nullMeasurableSet)
    rw [hEq]
    exact product_event_probability_le μ ν (E i) (hE i) (hConf i)
  change (μ.prod Q).real {z | ∃ i,(z.1,z.2 i)∈E i}≤_
  rw [Set.setOf_exists]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun i _ => hEach i))

end ProphetSecretary.Probability
