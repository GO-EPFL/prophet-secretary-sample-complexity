import ProphetSecretary.Statistics.SharedPilotReduction
import ProphetSecretary.Model.BudgetPadding
import ProphetSecretary.Model.HalfGuarantee
import Mathlib.Algebra.Order.Floor.Ring

/-! # Shared-pilot normalization and integer budget bounds -/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model

lemma Instance.size_pos_of_expectedMaximum_pos {n : ℕ} (P : Instance n) (hM : 0<P.expectedMaximum) : 0<n := by
  by_contra h
  have hn : n=0 := by omega
  subst n
  have hZero (x : Fin 0 → ℝ) : Instance.maximum x=0 :=
    le_antisymm (Instance.maximum_le x le_rfl (fun i => Fin.elim0 i)) (Instance.maximum_nonnegative x)
  unfold Instance.expectedMaximum at hM
  simp_rw [hZero] at hM
  simp only [integral_zero,lt_self_iff_false] at hM

end ProphetSecretary.Model

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model

noncomputable def boundedMeanFloor : ℝ :=1/65536

lemma boundedMeanFloor_positive : 0<boundedMeanFloor := by norm_num [boundedMeanFloor]
lemma boundedMeanFloor_lt_upper : boundedMeanFloor<1/64 := by norm_num [boundedMeanFloor]

lemma sampleBudget_div_three_le (k : ℕ) : sampleBudget (k/3)≤k := by rw [sampleBudget_eq]; omega

noncomputable def keyRequiredScale (K : ℝ) : ℕ :=268435456+Nat.ceil (131072*K)+1

lemma keyRequiredScale_large (K : ℝ) : 268435456≤keyRequiredScale K := by unfold keyRequiredScale; omega

lemma keyRequiredScale_ratio {K : ℝ} {m : ℕ} (hm : keyRequiredScale K≤m) :
    0≤optimalCompetitiveRatio-65536*K/(m:ℝ) := by
  have hmN : 0<m := by have h := keyRequiredScale_large K; omega
  have hmR : (0:ℝ)<m := Nat.cast_pos.mpr hmN
  have hCeil : Nat.ceil (131072*K)≤m := by unfold keyRequiredScale at hm; omega
  have hK : 131072*K≤(m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hCeil)
  have hDiv : 65536*K/(m:ℝ)≤(1/2:ℝ) := (div_le_iff₀ hmR).mpr (by linarith only [hK])
  linarith only [half_le_optimalCompetitiveRatio,hDiv]

lemma deficit_div_three_le {k : ℕ} (hk : 6≤k) {D : ℝ} (hD : 0≤D) :
    D/((k/3:ℕ):ℝ)≤6*D/(k:ℝ) := by
  have hmR : (0:ℝ)<((k/3:ℕ):ℝ) := by exact_mod_cast (show 0<k/3 by omega)
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hCompare : (k:ℝ)≤6*((k/3:ℕ):ℝ) := by exact_mod_cast (show k≤6*(k/3) by omega)
  apply (div_le_div_iff₀ hmR hkR).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hCompare hD]

end ProphetSecretary.Statistics.SharedPilot
