import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Explicit scales for the inverse-linear lower bound

The sample mass and tilt radius depend only on the signal and error
constants. At these scales the quadratic sampling error and the
four-thirds Taylor error use up less than half the linear signal.
The number of padding zeros is then chosen after the tilt.
-/

namespace ProphetSecretary.Analysis

noncomputable def durationLowerSampleMass (d A : ℝ) : ℝ := min 1 (d/(8*(A+1)))
noncomputable def durationLowerTiltRadius (d B C : ℝ) : ℝ :=
  min (1/4) (min (d/(8*(C+1))) ((d/(8*(B+1)))^3))

lemma durationLowerSampleMass_pos {d A : ℝ} (hd : 0<d) (hA : 0≤A) :
    0<durationLowerSampleMass d A := by unfold durationLowerSampleMass; positivity

lemma durationLowerTiltRadius_pos {d B C : ℝ} (hd : 0<d) (hB : 0≤B) (hC : 0≤C) :
    0<durationLowerTiltRadius d B C := by unfold durationLowerTiltRadius; positivity

/-- All small-error constants are fixed before the budget and tilt. -/
theorem durationLower_errors_le {d A B C t : ℝ} (hd : 0<d) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (ht : 0<t) (htSmall : t≤durationLowerTiltRadius d B C) (k : ℕ)
    (hk : (k:ℝ)*t≤durationLowerSampleMass d A) :
    A*(k:ℝ)*t^2+B*t^(4/3:ℝ)+C*t^2≤3*d*t/8 := by
  have hAq : 0<d/(8*(A+1)) := by positivity
  have hBq : 0<d/(8*(B+1)) := by positivity
  have hCq : 0<d/(8*(C+1)) := by positivity
  have hAstep : A*durationLowerSampleMass d A≤d/8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (d/(8*(A+1)))) hA
    have h' := mul_le_mul_of_nonneg_right (show A≤A+1 by linarith) hAq.le
    have he : (A+1)*(d/(8*(A+1)))=d/8 := by field_simp
    exact h.trans (h'.trans_eq he)
  have hAStep := (mul_le_mul_of_nonneg_left hk hA).trans hAstep
  have hAError : A*(k:ℝ)*t^2≤d*t/8 := by
    have h := mul_le_mul_of_nonneg_right hAStep ht.le
    nlinarith only [h]
  have htC : t≤d/(8*(C+1)) := htSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htB : t≤(d/(8*(B+1)))^3 := htSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCStep : C*t≤d/8 := by
    have h := mul_le_mul_of_nonneg_left htC hC
    have h' := mul_le_mul_of_nonneg_right (show C≤C+1 by linarith) hCq.le
    have he : (C+1)*(d/(8*(C+1)))=d/8 := by field_simp
    exact h.trans (h'.trans_eq he)
  have hCError : C*t^2≤d*t/8 := by
    have h := mul_le_mul_of_nonneg_right hCStep ht.le
    nlinarith only [h]
  have hCube : ((d/(8*(B+1)))^3)^(1/3:ℝ)=d/(8*(B+1)) := by
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hBq.le]
    norm_num
  have hRoot := Real.rpow_le_rpow ht.le htB (by norm_num : (0:ℝ)≤1/3)
  rw [hCube] at hRoot
  have hBStep : B*t^(1/3:ℝ)≤d/8 := by
    have h := mul_le_mul_of_nonneg_left hRoot hB
    have h' := mul_le_mul_of_nonneg_right (show B≤B+1 by linarith) hBq.le
    have he : (B+1)*(d/(8*(B+1)))=d/8 := by field_simp
    exact h.trans (h'.trans_eq he)
  have hPower : t^(4/3:ℝ)=t*t^(1/3:ℝ) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add ht,Real.rpow_one]
  have hBError : B*t^(4/3:ℝ)≤d*t/8 := by
    rw [hPower]
    have h := mul_le_mul_of_nonneg_right hBStep ht.le
    nlinarith only [h]
  linarith only [hAError,hBError,hCError]

lemma exists_duration_zeroPadding_error {e : ℝ} (he : 0<e) :
    ∃ N : ℕ,0<N ∧ 40/Real.sqrt (N:ℝ)≤e := by
  let q := 40/e
  have hq : 0<q := by dsimp only [q]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (1+q^2)
  have hNP : 0<(N:ℝ) := by nlinarith only [hN,sq_nonneg q]
  have hRoot : q≤Real.sqrt (N:ℝ) := by
    nlinarith only [hN,Real.sq_sqrt (Nat.cast_nonneg N),Real.sqrt_nonneg (N:ℝ)]
  refine ⟨N,Nat.cast_pos.mp hNP,(div_le_iff₀ (hq.trans_le hRoot)).mpr ?_⟩
  have h := mul_le_mul_of_nonneg_left hRoot he.le
  have heq : e*q=40 := by dsimp only [q]; field_simp
  rwa [heq] at h

end ProphetSecretary.Analysis
