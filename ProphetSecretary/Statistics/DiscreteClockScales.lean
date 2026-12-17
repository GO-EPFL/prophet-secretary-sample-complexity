import ProphetSecretary.Statistics.DiscreteFamilyCoupling
import ProphetSecretary.Statistics.CalibratedCoefficientGrid
import Mathlib.Data.Nat.Log

/-! # Public clock precision for discrete calibration -/

open Set
namespace ProphetSecretary.Statistics.Calibration

noncomputable def discreteClockDemand (n m : ℕ) (lo : ℝ) : ℕ :=
  max (m^3*(n+1)^2) ⌈(m:ℝ)/discretePolicyAccuracy m lo⌉₊

noncomputable def discreteClockBits (n m : ℕ) (lo : ℝ) : ℕ :=
  Nat.clog 2 (discreteClockDemand n m lo)

noncomputable def discreteClockGrid (n m : ℕ) (lo : ℝ) : ℕ :=
  2^discreteClockBits n m lo

lemma discreteClockGrid_pos (n m : ℕ) (lo : ℝ) : 0<discreteClockGrid n m lo := by
  unfold discreteClockGrid
  positivity

lemma discreteClockDemand_le_grid (n m : ℕ) (lo : ℝ) :
    discreteClockDemand n m lo≤discreteClockGrid n m lo := Nat.le_pow_clog (by decide) _

lemma discreteClockGrid_validation (n m : ℕ) (lo : ℝ) :
    m^3*(n+1)^2≤discreteClockGrid n m lo := (le_max_left _ _).trans (discreteClockDemand_le_grid n m lo)

lemma discreteClockGrid_mesh {n m : ℕ} (hm : 0<m) {lo : ℝ} (hlo : 0<lo) :
    1/(discreteClockGrid n m lo:ℝ)≤discretePolicyAccuracy m lo/(m:ℝ) := by
  have hM : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hL : 0≤calibratedCountCutoff m := by unfold calibratedCountCutoff; positivity
  have hh : 0<discretePolicyAccuracy m lo := by unfold discretePolicyAccuracy; positivity
  have hQ : (0:ℝ)<discreteClockGrid n m lo := Nat.cast_pos.mpr (discreteClockGrid_pos n m lo)
  have hDemand : (m:ℝ)/discretePolicyAccuracy m lo≤(discreteClockGrid n m lo:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (discreteClockDemand_le_grid n m lo)))
  apply (div_le_div_iff₀ hQ hM).mpr
  simpa only [one_mul,mul_one,mul_comm] using (div_le_iff₀ hh).mp hDemand

lemma familyGridSize_card_le {m : ℕ} (hm : 2≤m) {lo : ℝ} (hlo : 0≤lo) :
    familyGridSize m lo (1/4)+1≤m := by
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have h : (m:ℝ)*(1/4-lo)≤((m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
    have hProd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hlo
    nlinarith only [hmR,hProd]
  have hCeil : familyGridSize m lo (1/4)≤m-1 := Nat.ceil_le.mpr h
  omega

/-- The entire array of reported validation categories costs at most `1/m`.
The factor `J+1` counts policies, not offers. -/
lemma discreteClockGrid_record_error {n m J : ℕ} (hm : 0<m) (hJ : J+1≤m) (lo : ℝ) :
    (m:ℝ)*(((J+1:ℕ):ℝ)*(1/(discreteClockGrid n m lo:ℝ)))≤1/(m:ℝ) := by
  have hM : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hQ : (0:ℝ)<discreteClockGrid n m lo := Nat.cast_pos.mpr (discreteClockGrid_pos n m lo)
  have hGrid : (m:ℝ)^3≤discreteClockGrid n m lo := by
    have h := discreteClockGrid_validation n m lo
    have hN : 1≤(n+1)^2 := Nat.one_le_pow 2 (n+1) (by omega)
    have hNat : m^3≤m^3*(n+1)^2 := by simpa only [mul_one] using Nat.mul_le_mul_left (m^3) hN
    exact_mod_cast hNat.trans h
  have hJR : ((J+1:ℕ):ℝ)≤m := Nat.cast_le.mpr hJ
  have hNum : (m:ℝ)*((J+1:ℕ):ℝ)*m≤discreteClockGrid n m lo := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJR hM.le) hM.le
    nlinarith only [h,hGrid]
  rw [show (m:ℝ)*(((J+1:ℕ):ℝ)*(1/(discreteClockGrid n m lo:ℝ)))=
    ((m:ℝ)*((J+1:ℕ):ℝ))/(discreteClockGrid n m lo:ℝ) by ring]
  exact (div_le_div_iff₀ hQ hM).mpr (by simpa only [one_mul] using hNum)

/-- The collision cost over all validation profiles is at most `1/m`. -/
lemma discreteClockGrid_collision_error {n m : ℕ} (hm : 0<m) (lo : ℝ) :
    (m:ℝ)*(((n:ℝ)*((n:ℝ)-1))/(2*(discreteClockGrid n m lo:ℝ)))≤1/(m:ℝ) := by
  have hM : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hQ : (0:ℝ)<discreteClockGrid n m lo := Nat.cast_pos.mpr (discreteClockGrid_pos n m lo)
  have hGrid : (m:ℝ)^3*((n:ℝ)+1)^2≤discreteClockGrid n m lo := by
    exact_mod_cast discreteClockGrid_validation n m lo
  have hN : (n:ℝ)*((n:ℝ)-1)≤((n:ℝ)+1)^2 := by nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hMpow : (m:ℝ)^2≤(m:ℝ)^3 := by nlinarith only [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hm1)]
  have hNum := (mul_le_mul_of_nonneg_left hN (sq_nonneg (m:ℝ))).trans
    ((mul_le_mul_of_nonneg_right hMpow (sq_nonneg ((n:ℝ)+1))).trans hGrid)
  rw [show (m:ℝ)*(((n:ℝ)*((n:ℝ)-1))/(2*(discreteClockGrid n m lo:ℝ)))=
    ((m:ℝ)*((n:ℝ)*((n:ℝ)-1)))/(2*(discreteClockGrid n m lo:ℝ)) by ring]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2*(discreteClockGrid n m lo:ℝ)) hM).mpr
  nlinarith only [hNum,hQ]

lemma discretePolicyAccuracy_inv_polynomial {m : ℕ} {lo : ℝ} (hlo : 0<lo) :
    (discretePolicyAccuracy m lo)⁻¹≤(25/lo)*((m:ℝ)+1)^3 := by
  have hClog : Nat.clog 2 m≤m := Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self (n:=m)))
  have hClogR : (Nat.clog 2 m:ℝ)≤m := Nat.cast_le.mpr hClog
  have hL : 0≤calibratedCountCutoff m := by unfold calibratedCountCutoff; positivity
  have hBase : 1+calibratedCountCutoff m≤5*((m:ℝ)+1) := by
    unfold calibratedCountCutoff
    linarith only [hClogR,Nat.cast_nonneg (α:=ℝ) m]
  unfold discretePolicyAccuracy
  rw [inv_div]
  calc
    _ ≤ (((m:ℝ)+1)*(5*((m:ℝ)+1))^2)/lo := by
      apply div_le_div_of_nonneg_right _ hlo.le
      exact mul_le_mul (by linarith : (m:ℝ)≤(m:ℝ)+1)
        (pow_le_pow_left₀ (by positivity) hBase 2) (by positivity) (by positivity)
    _ = _ := by ring

lemma discreteClockGrid_polynomial {n m : ℕ} (hm : 2≤m) {lo : ℝ} (hlo : 0<lo) :
    (discreteClockGrid n m lo:ℝ)≤
      2*((m:ℝ)+1)^3*((n:ℝ)+1)^2+(50/lo)*((m:ℝ)+1)^4+2 := by
  let D := discreteClockDemand n m lo
  have hD : 1<D := by
    have h := le_max_left (m^3*(n+1)^2) ⌈(m:ℝ)/discretePolicyAccuracy m lo⌉₊
    have h1 : 1<(m^3*(n+1)^2) := by nlinarith [Nat.pow_le_pow_left hm 3,Nat.one_le_pow 2 (n+1) (by omega)]
    exact h1.trans_le h
  have hlog := Nat.clog_pos (by decide : 1<2) hD
  have hPow : discreteClockGrid n m lo<2*D := by
    have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) hD
    change 2^Nat.clog 2 D<2*D
    rw [← Nat.succ_pred_eq_of_pos hlog,pow_succ]
    omega
  have hmR : (0:ℝ)≤m := Nat.cast_nonneg m
  have hTol : (m:ℝ)/discretePolicyAccuracy m lo≤(25/lo)*((m:ℝ)+1)^4 := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul (by linarith : (m:ℝ)≤(m:ℝ)+1) (discretePolicyAccuracy_inv_polynomial (m:=m) hlo)
      (inv_nonneg.mpr (by unfold discretePolicyAccuracy; positivity)) (by positivity : (0:ℝ)≤(m:ℝ)+1)
    exact h.trans_eq (by ring)
  have hh : 0≤(m:ℝ)/discretePolicyAccuracy m lo := by unfold discretePolicyAccuracy; positivity
  have hCeil := (Nat.ceil_lt_add_one hh).le
  have hDReal : (D:ℝ)≤(m:ℝ)^3*((n:ℝ)+1)^2+(25/lo)*((m:ℝ)+1)^4+1 := by
    dsimp only [D,discreteClockDemand]
    rw [Nat.cast_max]
    apply max_le
    · push_cast
      linarith only [show 0≤(25/lo)*((m:ℝ)+1)^4 by positivity]
    · linarith only [hCeil,hTol,show 0≤(m:ℝ)^3*((n:ℝ)+1)^2 by positivity]
  have hPowR : (discreteClockGrid n m lo:ℝ)<2*(D:ℝ) := by exact_mod_cast hPow
  have hGrowth : (m:ℝ)^3*((n:ℝ)+1)^2≤((m:ℝ)+1)^3*((n:ℝ)+1)^2 := by gcongr; linarith
  calc
    _ ≤ 2*(D:ℝ) := hPowR.le
    _ ≤ 2*((m:ℝ)^3*((n:ℝ)+1)^2+(25/lo)*((m:ℝ)+1)^4+1) :=
      mul_le_mul_of_nonneg_left hDReal (by norm_num)
    _ = 2*((m:ℝ)^3*((n:ℝ)+1)^2)+(50/lo)*((m:ℝ)+1)^4+2 := by ring
    _ ≤ _ := by linarith only [hGrowth]

end ProphetSecretary.Statistics.Calibration
