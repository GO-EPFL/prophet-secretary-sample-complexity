import ProphetSecretary.Statistics.CalibratedFairCalls
import ProphetSecretary.Statistics.CalibratedPolynomialWork

/-! # Polynomial bounds for public fair-bit query precision -/

open Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Probability

lemma publicFairPrecision_le_inv_grid (n m : ℕ) [NeZero m] (h : ℝ) (hh : h∈Ioo (0 : ℝ) 1) :
    (calibrationFairPrecision n m h hh : ℝ) ≤ 2/plannerGridTolerance n (calibrationWeightBound m) h+3 := by
  let β := calibrationWeightBound m
  let δ := plannerGridTolerance n β h
  have hβ := calibrationWeightBound_ge_one (m := m)
  have hδ := plannerGridTolerance_pos n (zero_lt_one.trans_le hβ) hh.1
  have hδ1 := plannerGridTolerance_lt_one n hβ hh.2.le
  have hlog4 : 1≤Real.log 4 := by
    have h := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (show (3 : ℝ)≤4 by norm_num))
    simpa only [Real.log_exp] using h
  have hlog : 0≤Real.log (1/δ) := Real.log_nonneg
    ((one_le_div hδ).mpr (by simpa only [one_mul] using hδ1.le))
  have hC := (countedPlannerBitPrecision_correct n hβ hh.1 hh.2.le
    (exists_confidence_level hδ hδ1)).2.2.1
  have hC' : (calibrationFairPrecision n m h hh : ℝ)<
      2*(Real.log (1/δ)/Real.log 4)+3 := hC
  have hDiv : Real.log (1/δ)/Real.log 4≤1/δ :=
    (div_le_self hlog hlog4).trans (Real.log_le_self (by positivity))
  change _ ≤ 2/δ+3
  exact hC'.le.trans (by
    rw [show 2/δ=2*(1/δ) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hDiv (by norm_num)) le_rfl)

lemma publicFairPrecision_polynomial (n m : ℕ) [NeZero m] {h A : ℝ}
    (hh : h∈Ioo (0 : ℝ) 1) (hA : 0≤A) (hInv : h⁻¹≤A*((m : ℝ)+1)^3) :
    (calibrationFairPrecision n m h hh : ℝ) ≤
      (40*((4 : ℝ)^8*2^32*A)+3)*((n : ℝ)+m+2)^36 := by
  let N := (n : ℝ)+m+2
  let B := (4 : ℝ)^8*2^32
  let β := calibrationWeightBound m
  have hn : (0 : ℝ)≤n := Nat.cast_nonneg n
  have hm : (0 : ℝ)≤m := Nat.cast_nonneg m
  have hN : 1≤N := by dsimp [N]; linarith only [hn,hm]
  have hNM : (m : ℝ)+1≤N := by dsimp [N]; linarith only [hn]
  have hb : β≤B*N^32 :=
    (calibrationWeightBound_poly m).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNM _) (by positivity))
  have hi : h⁻¹≤A*N^3 :=
    hInv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNM _) hA)
  have hn' : 10*(n : ℝ)+4≤14*N := by dsimp [N]; linarith only [hn,hm]
  have hb0 : 0≤β := zero_le_one.trans (calibrationWeightBound_ge_one (m := m))
  have hMul : β*(10*(n : ℝ)+4)*h⁻¹≤(B*N^32)*(14*N)*(A*N^3) :=
    mul_le_mul (mul_le_mul hb hn' (by positivity) (by positivity))
      hi (inv_pos.mpr hh.1).le (by positivity)
  have hAlg : 2/plannerGridTolerance n β h=(8/3)*(β*(10*(n : ℝ)+4)*h⁻¹) := by
    unfold plannerGridTolerance
    rw [div_div_eq_mul_div]
    ring
  calc
    _ ≤ 2/plannerGridTolerance n β h+3 := publicFairPrecision_le_inv_grid n m h hh
    _ = (8/3)*(β*(10*(n : ℝ)+4)*h⁻¹)+3 := by rw [hAlg]
    _ ≤ (8/3)*((B*N^32)*(14*N)*(A*N^3))+3 :=
      add_le_add (mul_le_mul_of_nonneg_left hMul (by norm_num)) le_rfl
    _ = ((112/3)*(B*A))*N^36+3 := by
      rw [show (36 : ℕ)=32+1+3 by decide,pow_add,pow_add,pow_one]
      have h : ((112/3 : ℝ))=(8/3)*14 := by norm_num
      rw [h]
      ac_rfl
    _ ≤ (40*(B*A)+3)*N^36 := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hN))


end ProphetSecretary.Statistics.Calibration
