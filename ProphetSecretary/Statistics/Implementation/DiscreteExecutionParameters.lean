import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyCalls
import ProphetSecretary.Statistics.DiscreteKeyParameters
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteClockScale
import ProphetSecretary.Statistics.PublicFairPrecisionBounds

/-! # Fixed public schedules for polynomial discrete execution -/

open Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Model ProphetSecretary.Probability

structure DiscreteExecutionParameters where
  n : ℕ
  m : ℕ
  Y : ℕ
  positive_n : 0<n
  two_le : 2≤m

namespace DiscreteExecutionParameters

instance (x : DiscreteExecutionParameters) : NeZero x.n := ⟨Nat.ne_of_gt x.positive_n⟩
instance (x : DiscreteExecutionParameters) : NeZero x.m := ⟨by have := x.two_le; omega⟩

def size (x : DiscreteExecutionParameters) : ℕ := x.n+x.m+x.Y+2
lemma size_pos (x : DiscreteExecutionParameters) : 0<x.size := by unfold size; omega

def loRat (_x : DiscreteExecutionParameters) : ℚ := 1/(2:ℚ)^67
noncomputable def lo (x : DiscreteExecutionParameters) : ℝ := (x.loRat:ℝ)
lemma lo_mem (x : DiscreteExecutionParameters) : x.lo∈Ioo (0:ℝ) (1/4) := by
  norm_num [lo,loRat]

noncomputable def grid (x : DiscreteExecutionParameters) : ℕ := familyGridSize x.m x.lo (1/4)
lemma grid_pos (x : DiscreteExecutionParameters) : 0<x.grid :=
  familyGridSize_pos (NeZero.pos x.m) x.lo_mem.2
lemma grid_le (x : DiscreteExecutionParameters) : x.grid≤x.m :=
  familyGridSize_le (by linarith only [x.lo_mem.1])

def targetAccuracy (x : DiscreteExecutionParameters) : ℚ :=1/(x.m:ℚ)
noncomputable def targetFailure (x : DiscreteExecutionParameters) : ℚ :=1/((x.m:ℚ)^2*(x.grid+1))
def policyAccuracy (x : DiscreteExecutionParameters) : ℚ :=
  x.loRat/((x.m:ℚ)*(1+4*(Nat.clog 2 x.m:ℚ))^2)
noncomputable def policyFailure (x : DiscreteExecutionParameters) : ℚ :=1/((x.m:ℚ)^2*x.n*(x.grid+1))

lemma targetAccuracy_cast (x : DiscreteExecutionParameters) :
    (x.targetAccuracy:ℝ)=1/(x.m:ℝ) := by simp only [targetAccuracy,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
lemma targetFailure_cast (x : DiscreteExecutionParameters) :
    (x.targetFailure:ℝ)=1/((x.m:ℝ)^2*(x.grid+1)) := by
  simp only [targetFailure,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add]
lemma policyAccuracy_cast (x : DiscreteExecutionParameters) :
    (x.policyAccuracy:ℝ)=discretePolicyAccuracy x.m x.lo := by
  simp only [policyAccuracy,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
    discretePolicyAccuracy,calibratedCountCutoff,lo]
lemma policyFailure_cast (x : DiscreteExecutionParameters) :
    (x.policyFailure:ℝ)=discretePolicyFailureBound x.n x.m x.grid := by
  simp only [policyFailure,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,
    discretePolicyFailureBound]

lemma targetAccuracy_mem (x : DiscreteExecutionParameters) : (x.targetAccuracy:ℝ)∈Ioo (0:ℝ) 1 := by
  rw [x.targetAccuracy_cast]
  exact inverseSampleAccuracy_mem x.m x.two_le
lemma targetFailure_mem (x : DiscreteExecutionParameters) : (x.targetFailure:ℝ)∈Ioo (0:ℝ) 1 := by
  rw [x.targetFailure_cast]
  exact discreteTargetFailureBudget_mem x.m x.grid (NeZero.pos x.m) x.grid_pos
lemma policyAccuracy_mem (x : DiscreteExecutionParameters) : (x.policyAccuracy:ℝ)∈Ioo (0:ℝ) 1 := by
  rw [x.policyAccuracy_cast]
  exact discretePolicyAccuracy_mem x.m (NeZero.pos x.m) x.lo_mem.1 x.lo_mem.2.le
lemma policyFailure_mem (x : DiscreteExecutionParameters) : (x.policyFailure:ℝ)∈Ioo (0:ℝ) 1 := by
  rw [x.policyFailure_cast]
  exact discretePolicyFailureBudget_mem x.n x.m x.grid x.positive_n (NeZero.pos x.m) x.grid_pos

noncomputable def targetSchedule (x : DiscreteExecutionParameters) : FairCallSchedule :=
  publicDiscreteKeySchedule x.n x.m x.targetAccuracy x.targetFailure x.targetAccuracy_mem x.targetFailure_mem
noncomputable def policySchedule (x : DiscreteExecutionParameters) : FairCallSchedule :=
  publicDiscreteKeySchedule x.n x.m x.policyAccuracy x.policyFailure x.policyAccuracy_mem x.policyFailure_mem
noncomputable def schedule (target : Bool) (x : DiscreteExecutionParameters) : FairCallSchedule :=
  if target then x.targetSchedule else x.policySchedule

noncomputable def accuracyInverseConstant : ℝ := 50/(1/(2:ℝ)^67)+2
private lemma accuracyInverseConstant_pos : 0<accuracyInverseConstant := by unfold accuracyInverseConstant; positivity

lemma accuracy_inverse_bound (target : Bool) (x : DiscreteExecutionParameters) :
    (((schedule target x).accuracy:ℝ)/2)⁻¹≤accuracyInverseConstant*((x.m:ℝ)+1)^3 := by
  have hm : (0:ℝ)≤x.m := Nat.cast_nonneg _
  have hPow : (x.m:ℝ)≤((x.m:ℝ)+1)^3 := by
    have h := pow_le_pow_right₀ (show (1:ℝ)≤(x.m:ℝ)+1 by linarith only [hm]) (by decide : 1≤3)
    simp only [pow_one] at h
    exact (by linarith only [hm] : (x.m:ℝ)≤(x.m:ℝ)+1).trans h
  cases target
  · change ((x.policyAccuracy:ℝ)/2)⁻¹≤_
    rw [x.policyAccuracy_cast,inv_div,div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_left (discretePolicyAccuracy_inv_polynomial (m:=x.m) x.lo_mem.1) (by norm_num : (0:ℝ)≤2)
    have hC : 2*(25/x.lo)≤accuracyInverseConstant := by unfold accuracyInverseConstant lo loRat; push_cast; linarith
    exact h.trans (by convert mul_le_mul_of_nonneg_right hC (by positivity : (0:ℝ)≤((x.m:ℝ)+1)^3) using 1; ring)
  · change ((x.targetAccuracy:ℝ)/2)⁻¹≤_
    simp only [x.targetAccuracy_cast,div_eq_mul_inv,one_mul,mul_inv_rev,inv_inv]
    have hC : (2:ℝ)≤accuracyInverseConstant := by
      unfold accuracyInverseConstant
      have h0 : (0:ℝ)≤50/(1/(2:ℝ)^67) := by positivity
      linarith only [h0]
    exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤2)).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))

end DiscreteExecutionParameters
end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration.DiscreteExecutionParameters
open ProphetSecretary.Analysis ProphetSecretary.Model ProphetSecretary.Probability
open Set

lemma schedule_accuracy_mem (target : Bool) (x : DiscreteExecutionParameters) :
    ((schedule target x).accuracy:ℝ)∈Ioo (0:ℝ) 1 := by
  cases target
  · exact x.policyAccuracy_mem
  · exact x.targetAccuracy_mem

lemma schedule_level (target : Bool) (x : DiscreteExecutionParameters) :
    (schedule target x).level=calibrationPlannerLevel x.m (((schedule target x).accuracy:ℝ)/2) := by
  cases target <;> rfl
lemma schedule_bits (target : Bool) (x : DiscreteExecutionParameters) :
    (schedule target x).bits=calibrationFairPrecision ((x.n+1)^2) x.m
      ((schedule target x).accuracy:ℝ) (schedule_accuracy_mem target x) := by
  cases target <;> rfl

/-- The recursion tree size is polynomial for both public tolerances. -/
theorem schedule_sixteen_level_polynomial (target : Bool) :
    HasPolynomialWorkBound size (fun x => (16:ℕ)^(schedule target x).level) := by
  let C := (6400:ℝ)^4*((4:ℝ)^8*2^32*accuracyInverseConstant)^8
  apply HasPolynomialWorkBound.of_real_bound C 280
  intro x
  have hh := schedule_accuracy_mem target x
  have hHalf : ((schedule target x).accuracy:ℝ)/2∈Ioo (0:ℝ) 1 :=
    ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have h := calibrationLevel_poly hHalf accuracyInverseConstant_pos.le (accuracy_inverse_bound target x)
  rw [←schedule_level target x] at h
  have hm : (x.m:ℝ)+1≤(x.size:ℝ) := by exact_mod_cast (show x.m+1≤x.size by unfold size; omega)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 280) (by positivity))

theorem schedule_level_polynomial (target : Bool) :
    HasPolynomialWorkBound size (fun x => (13:ℕ)^(schedule target x).level) :=
  (schedule_sixteen_level_polynomial target).of_le (fun _ => Nat.pow_le_pow_left (by decide) _)

/-- The finite sampler precision is polynomial in the public input size. -/
theorem schedule_bits_polynomial (target : Bool) :
    HasPolynomialWorkBound size (fun x => (schedule target x).bits) := by
  let C :=40*((4:ℝ)^8*2^32*accuracyInverseConstant)+3
  apply HasPolynomialWorkBound.of_real_bound (C*2^36) 72
  intro x
  have hh := schedule_accuracy_mem target x
  have hInv : ((schedule target x).accuracy:ℝ)⁻¹≤accuracyInverseConstant*((x.m:ℝ)+1)^3 := by
    apply le_trans _ (accuracy_inverse_bound target x)
    rw [inv_div,div_eq_mul_inv]
    have h := inv_nonneg.mpr hh.1.le
    linarith only [h]
  have h := publicFairPrecision_polynomial ((x.n+1)^2) x.m hh accuracyInverseConstant_pos.le hInv
  rw [←schedule_bits target x] at h
  have hSize : (1:ℝ)≤(x.size:ℝ) := by exact_mod_cast (show 1≤x.size by have := x.size_pos; omega)
  have hn : (x.n:ℝ)+1≤(x.size:ℝ) := by exact_mod_cast (show x.n+1≤x.size by unfold size; omega)
  have hm : (x.m:ℝ)+2≤(x.size:ℝ) := by exact_mod_cast (show x.m+2≤x.size by unfold size; omega)
  have hSquare : (x.size:ℝ)≤(x.size:ℝ)^2 := by nlinarith only [hSize]
  have hN : ((((x.n+1)^2:ℕ):ℝ)+(x.m:ℝ)+2)≤2*(x.size:ℝ)^2 := by
    have hPow := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(x.n:ℝ)+1) hn 2
    push_cast
    nlinarith only [hPow,hm,hSquare]
  have hC : 0≤C := by
    have hA := accuracyInverseConstant_pos
    dsimp [C]
    positivity
  calc
    ((schedule target x).bits:ℝ) ≤ C*((((x.n+1)^2:ℕ):ℝ)+(x.m:ℝ)+2)^36 := h
    _ ≤ C*(2*(x.size:ℝ)^2)^36 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hN 36) hC
    _ = (C*2^36)*(x.size:ℝ)^72 := by rw [mul_pow,←pow_mul]; ring

private lemma confidenceCopies_congr {p q : ℝ} (h : p=q)
    (H : ∃ j : ℕ,(1/4:ℝ)^j≤p) (G : ∃ j : ℕ,(1/4:ℝ)^j≤q) :
    confidenceCopyCount p H=confidenceCopyCount q G := by subst q; rfl

lemma schedule_copies_bound (target : Bool) (x : DiscreteExecutionParameters) :
    confidenceCopyCount ((schedule target x).failure:ℝ) (schedule target x).realConfidence+1≤12*x.size^4 := by
  cases target
  · have hp : ((schedule false x).failure:ℝ)=policyFailureBound x.n x.m x.grid := x.policyFailure_cast
    let H : ∃ j : ℕ,(1/4:ℝ)^j≤policyFailureBound x.n x.m x.grid := hp ▸ (schedule false x).realConfidence
    have h := thresholdCopies_poly x.n x.m x.grid x.positive_n (NeZero.pos x.m) x.grid_le H
    rw [confidenceCopies_congr hp _ H]
    exact h.trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by unfold size; omega) 4))
  · have hp : ((schedule true x).failure:ℝ)=policyFailureBound 1 x.m x.grid := by
      rw [show (schedule true x).failure=x.targetFailure from rfl]
      simpa only [policyFailureBound,Nat.cast_one,mul_one] using x.targetFailure_cast
    let H : ∃ j : ℕ,(1/4:ℝ)^j≤policyFailureBound 1 x.m x.grid := hp ▸ (schedule true x).realConfidence
    have h := thresholdCopies_poly 1 x.m x.grid (by omega) (NeZero.pos x.m) x.grid_le H
    rw [confidenceCopies_congr hp _ H]
    have hSize : 1+x.m+2≤x.size := by have := x.positive_n; unfold size; omega
    exact h.trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hSize 4))

theorem schedule_copies_polynomial (target : Bool) :
    HasPolynomialWorkBound size (fun x =>
      confidenceCopyCount ((schedule target x).failure:ℝ) (schedule target x).realConfidence) :=
  ⟨12,4,fun x => (Nat.le_succ _).trans (schedule_copies_bound target x)⟩

noncomputable def clockBits (x : DiscreteExecutionParameters) : ℕ :=discreteClockBits x.n x.m x.lo
lemma clockBits_eq_computed (x : DiscreteExecutionParameters) :
    x.clockBits=(countedBinaryDiscreteClockScale x.n x.m (2^67)).bits := by
  unfold clockBits
  rw [countedBinaryDiscreteClockScale_value]
  congr 1
  norm_num [lo,loRat]

theorem clockBits_polynomial : HasPolynomialWorkBound size clockBits := by
  let C :=(2^67:ℕ).bits.length+3
  have hB : HasPolynomialWorkBound size (fun x => x.size+C) :=
    HasPolynomialWorkBound.add size_pos (HasPolynomialWorkBound.size size) (HasPolynomialWorkBound.const size C)
  have hBudget := HasPolynomialWorkBound.mul (HasPolynomialWorkBound.const size 64)
    (HasPolynomialWorkBound.add size_pos hB (HasPolynomialWorkBound.const size 1))
  apply hBudget.of_le
  intro x
  rw [clockBits_eq_computed]
  apply (countedBinaryDiscreteClockScale_bounds x.n x.m (2^67) (x.size+C) ?_ ?_ ?_ ?_).1
  · rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=x.n))).trans (by unfold size; omega)
  · rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=x.m))).trans (by unfold size; omega)
  · dsimp only [C]
    omega
  · dsimp only [C]
    omega

/-- A single public parameter record fixes polynomial recursion, precision,
confidence and clock budgets before any observation or random outcome. -/
theorem schedules_polynomial :
    (∀ target,HasPolynomialWorkBound size (fun x => (schedule target x).bits)) ∧
    (∀ target,HasPolynomialWorkBound size (fun x => 13^(schedule target x).level)) ∧
    (∀ target,HasPolynomialWorkBound size (fun x =>
      confidenceCopyCount ((schedule target x).failure:ℝ) (schedule target x).realConfidence)) ∧
    HasPolynomialWorkBound size clockBits :=
  ⟨schedule_bits_polynomial,schedule_level_polynomial,schedule_copies_polynomial,clockBits_polynomial⟩

end ProphetSecretary.Statistics.Calibration.DiscreteExecutionParameters
