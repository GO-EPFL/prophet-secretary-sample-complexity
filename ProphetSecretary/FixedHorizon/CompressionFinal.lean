import ProphetSecretary.FixedHorizon.CompressionCritical
import ProphetSecretary.FixedHorizon.CompressionTelescope

/-!
# Near-critical bounded product instances at every sufficiently large horizon

The independent group maxima have exactly m slots. The proof uses the full
optimal scalar value of each intermediate product, including policies which
may condition on the history of zero arrivals.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

lemma compressed_normalized_gap_le {n m : ℕ} (P : Instance n) (g : Fin n → Fin m)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {w S : ℝ} (hw : w ∈ Icc (1/8:ℝ) (7/8)) (hS : P.totalFirstMoment ≤ S)
    (hcost : ∑ j, mergeCost (marginalMeans P) g j ≤ 2*S^2/m) :
    normalizedScalarGap (compressed P g) w ≤ normalizedScalarGap P w +
      mergeConstant S (1/8) * (2*S^2/m) := by
  have hw0 : 0 < w := by linarith only [hw.1]
  have hw1 : w ≤ 1 := by linarith only [hw.2]
  let z := (1-w)/w
  have hz : 1/8 ≤ z := by
    apply (le_div_iff₀ hw0).mpr
    linarith only [hw.2]
  have hz0 : 0 ≤ z := by linarith only [hz]
  have he (k : ℕ) (R : Instance k) (hR : Integrable Instance.maximum R.valuesLaw) :
      normalizedScalarGap R w = w * scalarGap R 1 z := by
    have h := scalarGap_smul R hR hw0.le zero_le_one hz0
    rw [mul_one, show w*z = 1-w by unfold z; field_simp] at h
    exact h
  have h0 : 0 ≤ S := (show 0 ≤ P.totalFirstMoment from
    Finset.sum_nonneg fun i _ => marginalMeans_nonneg P i).trans hS
  have hk := mergeConstant_nonnegative h0 (show (0:ℝ) < 1/8 by norm_num)
  have h1 := (compressed_value_le P g hcap hS (by norm_num) hz).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost hk))
  have h2 : scalarGap (compressed P g) 1 z ≤ scalarGap P 1 z +
      mergeConstant S (1/8) * (2*S^2/m) := by
    unfold scalarGap
    rw [compressed_expectedMaximum]
    linarith only [h1]
  rw [he n P (P.integrable_maximum_of_bounded hcap),
    he m _ ((compressed P g).integrable_maximum_of_bounded (compressed_bounded P g zero_le_one hcap))]
  apply (mul_le_mul_of_nonneg_left h2 hw0.le).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hw1)

/-- Quantitative compression at the global competitive ratio. -/
theorem exists_fixed_horizon_compression :
    ∃ S G : ℝ, 0 ≤ S ∧ 0 ≤ G ∧ ∀ᶠ m : ℕ in atTop, ∃ P : Instance m, ∃ w : ℝ,
      (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) ∧ 1/8 ≤ P.expectedMaximum ∧
      w ∈ Icc (1/8:ℝ) (7/8) ∧ normalizedScalarGap P w ≤ G/m ∧ P.totalFirstMoment ≤ S := by
  obtain ⟨S, h⟩ := exists_bounded_grouped_nearCritical
  have hS : 0 ≤ S := by
    obtain ⟨_,_,P,_,_,_,_,_,_,hP,_⟩ := h.exists
    exact (show 0 ≤ P.totalFirstMoment from Finset.sum_nonneg
      (fun i _ => marginalMeans_nonneg P i)).trans hP
  let K := mergeConstant S (1/8)
  have hK : 0 ≤ K := mergeConstant_nonnegative hS (by norm_num)
  refine ⟨S, 5 + K * (2*S^2), hS, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with m hgroup hm
  obtain ⟨n, P, w, g, hcap, hM, hw, hgap, hmean, hmax, hmass, hQ, hcost⟩ := hgroup
  refine ⟨compressed P g, w, hQ, hM.trans_eq hmax.symm, hw, ?_, hmass⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 5/(m : ℝ)^2 ≤ 5/(m : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith only [hm1])
  apply (compressed_normalized_gap_le P g hcap hw hmean hcost).trans
  exact (add_le_add (hgap.trans hs) le_rfl).trans_eq (by unfold K; ring)

end ProphetSecretary.FixedHorizon
