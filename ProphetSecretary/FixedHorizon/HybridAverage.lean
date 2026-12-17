import ProphetSecretary.FixedHorizon.HybridPointwise
import ProphetSecretary.FixedHorizon.HybridMix

/-! # Integrating the local comparison on a fresh trajectory -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable section

variable {n : ℕ}

def rawCost (P Q : Instance n) (z : ℝ) : ℝ :=
  ∑ i, ∫ ω, rawLoss P Q z i ω ∂P.worldLaw coinLaw

def policyRegret {A : Type} [MeasurableSpace A] (P : Instance n)
    (ν : Measure A) (π : Policy A n) (z : ℝ) : ℝ :=
  optimalScalarValue P 1 z -
    ∫ ω, 1*π.reward ω.2.2 Finset.univ ω.1 ω.2.1 + z*stop π ω ∂P.worldLaw ν

lemma policyRegret_bounds {A : Type} [MeasurableSpace A] (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (ν : Measure A) [IsProbabilityMeasure ν] (π : Policy A n) (hπ : π.IsMeasurable)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ policyRegret P ν π z ∧ policyRegret P ν π z ≤ P.expectedMaximum + z := by
  let R := RandomizedPolicy.ofRule ν π hπ
  have h := optimalScalarValue_le_benchmark P hP zero_le_one hz
  change 0 ≤ optimalScalarValue P 1 z - R.scalarObjective P 1 z ∧
    optimalScalarValue P 1 z - R.scalarObjective P 1 z ≤ _
  exact ⟨sub_nonneg.mpr (scalarObjective_le_optimal R P hP zero_le_one hz),
    (sub_le_self _ (R.scalarObjective_nonnegative P hP zero_le_one hz)).trans (by simpa using h)⟩

lemma per_candidate_count_cost (P Q : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hM : P.expectedMaximum ≤ 1/64)
    {z d : ℝ} (hz : 0 < z) (hz' : z ≤ 1/4) (hd : 0 ≤ d) (hd' : d ≤ z/8)
    (s width : ℝ) (i : Fin n) :
    (∫ ω : World n (Unit × ℝ), (countRule Q z d s width).arrivalBellmanLoss
      P 1 z ω.2.2 ω.1 ω.2.1 i ∂P.worldLaw coinLaw) ≤
      2 * ((∫ ω, rawLoss P Q z i ω ∂P.worldLaw coinLaw) +
        (∫ ω, rawLoss P Q (z+d) i ω ∂P.worldLaw coinLaw) +
        (∫ ω, rawLoss P Q (z-d) i ω ∂P.worldLaw coinLaw)) +
      4*(4*d/z)^2*(2*P.totalFirstMoment+z)/z * (∫ x, x ∂P.law i) := by
  have hZ := (rawLoss_integral P Q hP hQ hz.le i).1
  have hA := (rawLoss_integral P Q hP hQ (add_nonneg hz.le hd) i).1
  have hB := (rawLoss_integral P Q hP hQ (show 0 ≤ z-d by linarith) i).1
  have hC := bandCost_int P hP coinLaw hz (4*d/z) i
  have hR := countRule_measurable Q hQ hd (by linarith : d ≤ z) s width
  have hu := (P.world_clock_measurePreserving coinLaw i).quasiMeasurePreserving.ae
    (Instance.uniformClock.ae_ne 1)
  have hmono := integral_mono_ae
    ((countRule Q z d s width).integrable_arrivalBellmanLoss hR P hP coinLaw zero_lt_one hz.le i)
    ((((hZ.add hA).add hB).const_mul 2).add hC) (by
      filter_upwards [P.world_clocks_mem_unitInterval coinLaw,hu,
        (P.world_value_measurePreserving coinLaw i).quasiMeasurePreserving.ae (P.nonnegative i)]
          with ω hω hn hx
      exact count_loss_pointwise P Q hP hQ hM hz hz' hd hd' s width i ω hx
        ⟨(hω i).1,lt_of_le_of_ne (hω i).2 hn⟩)
  rw [integral_add' (((hZ.add hA).add hB).const_mul 2) hC,integral_const_mul,
      integral_add' (hZ.add hA) hB,integral_add' hZ hA] at hmono
  exact hmono.trans (add_le_add le_rfl (bandCost_le P hP coinLaw hz (by positivity)
    ((div_le_iff₀ hz).mpr (by linarith)) i))

theorem count_cost (P Q : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hM : P.expectedMaximum ≤ 1/64)
    {z d lo : ℝ} (hlo : 0 < lo) (hz : lo ≤ z) (hz' : z ≤ 1/4) (hd : 0 ≤ d) (hd' : d ≤ lo/8)
    (s width : ℝ) :
    policyRegret P coinLaw (countRule Q z d s width) z ≤
      2*(rawCost P Q z + rawCost P Q (z+d) + rawCost P Q (z-d)) +
      128/lo^3 * P.totalFirstMoment * (1+P.totalFirstMoment)*d^2 := by
  let π := RandomizedPolicy.ofRule coinLaw (countRule Q z d s width)
    (countRule_measurable Q hQ hd (by linarith) s width)
  have hx := π.scalarRegret_le_sum_arrivalLoss P hP zero_lt_one (hlo.le.trans hz)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => per_candidate_count_cost P Q hP hQ hM (hlo.trans_le hz) hz' hd
      (by linarith) s width i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h
  apply hx.trans (h.trans _)
  apply add_le_add le_rfl
  have hS := P.totalFirstMoment_nonnegative
  have hz0 := hlo.trans_le hz
  change 4*(4*d/z)^2*(2*P.totalFirstMoment+z)/z * P.totalFirstMoment ≤ _
  rw [show 4*(4*d/z)^2*(2*P.totalFirstMoment+z)/z * P.totalFirstMoment =
    (64*d^2*(2*P.totalFirstMoment+z)*P.totalFirstMoment)/z^3 by field_simp; ring,
    show 128/lo^3 * P.totalFirstMoment * (1+P.totalFirstMoment)*d^2 =
    (64*d^2*(2*P.totalFirstMoment+2)*P.totalFirstMoment)/lo^3 by ring]
  gcongr
  linarith

end

end ProphetSecretary.FixedHorizon
