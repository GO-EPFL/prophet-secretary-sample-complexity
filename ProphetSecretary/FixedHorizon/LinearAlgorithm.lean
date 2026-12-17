import ProphetSecretary.FixedHorizon.BoundedAlgorithm
import ProphetSecretary.FixedHorizon.ScaleConclusion

/-! # Linear sample complexity with a strict margin over the uniform ratio

The constants and the sample multiplier are chosen before the horizon
and the input laws. The algorithm uses three blocks of the same size.
-/

open MeasureTheory Filter Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Statistics.SharedPilot

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem linear_algorithm :
    ∃ (A : ℕ) (α s M p b a : ℝ), 0 < A ∧ 0 < a ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] [NeZero (A*n)] (hJ : 0 < A*n*n),
        2 ≤ A*n ∧ b/(n:ℝ) ∈ Ico (0:ℝ) (1/2) ∧
        (Runtime.full n (A*n) (A*n*n) leftEnd (α/root n) s (8*M*root n) p (b/n) hJ).Guarantees
          (optimalCompetitiveRatio+a/n) ∧ feasible n (-(a/n)) (3*(A*n)) := by
  have hlo := left_range.1
  have hl := left_range.2
  have hμ : 0 < floorMean := boundedMeanFloor_positive
  obtain ⟨S,D,η,hS,hD,hη,hgeom⟩ := discrete_gap_diameter_constants floorMean leftEnd hμ hlo hl
  obtain ⟨K,hK,hlocal⟩ := coefficient_diameter hlo (by linarith : leftEnd ≤ 1/2) hS hμ
  obtain ⟨L,hL,ht⟩ := empiricalTarget_uniform hlo hl.le hS hμ hη
  obtain ⟨s,κ,d₀,M,H,c,hs,hκ,hd₀,hdmax,hM,hH,hc,hgain⟩ :=
    rounded_selected_count_gain hlo hl.le hS hμ
  obtain ⟨C,hC,hcost⟩ := cost_control_exists hlo hl.le hμ hS hD hK hL
    (show 0 ≤ stepError leftEnd by unfold stepError; positivity)
  obtain ⟨A,α,p,b,a,hA,hα,hp,hb,ha,hA',hsc⟩ := choose_scale hlo hμ hκ hd₀ hH hc hS hη hC
  obtain ⟨m₀,ht'⟩ := eventually_atTop.mp ht
  refine ⟨A,α,s,M,p,b,a/2,hA,half_pos ha,?_⟩
  filter_upwards [eventually_ge_atTop (max m₀ 268435456),hsc] with n hn h
  intro _ _ hJ
  have hm : 268435456 ≤ A*n := ((le_max_right _ _).trans hn).trans (Nat.le_mul_of_pos_left n hA)
  have hm' : m₀ ≤ A*n := ((le_max_left _ _).trans hn).trans (Nat.le_mul_of_pos_left n hA)
  have hn' := NeZero.pos n
  obtain ⟨hd,hkd,hb',ha',hscale⟩ := h
  have hshift : b/(n:ℝ) ∈ Ico (0:ℝ) (1/2) :=
    ⟨div_nonneg hb.le (Nat.cast_nonneg _),hb'.trans_lt (by norm_num)⟩
  have hbounded := bounded_algorithm (by omega) hJ hκ hD hK hd.1 (hd.2.trans hdmax)
    hM hp hshift hcost hscale (hgeom n) (hlocal n) (ht' _ hm' n) (s:=s) (by
      intro P hcap hmax Seed _ ν _ Z hZ hRange hsmall hmin hprob i
      exact hgain n P hcap hsmall hmin hmax (A*n) Seed ν Z hZ hRange _ hd hkd hprob i)
  have hsize : 6*(n:ℝ) ≤ a*((A*n:ℕ):ℝ) := by
    rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg n)
  have hfull := lift_fixed_budget hn' hm _ ha ha' hsize hbounded
  rw [show a/(2*(n:ℝ)) = a/2/n by ring] at hfull
  exact ⟨by omega,hshift,hfull⟩

theorem fixed_horizon_upper :
    ∃ (A : ℕ) (a : ℝ), 0 < A ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      feasible n (-(a/n)) (3*(A*n)) := by
  obtain ⟨A,α,s,M,p,b,a,hA,ha,h⟩ := linear_algorithm
  refine ⟨A,a,hA,ha,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with n hn h'
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (A*n) := ⟨(Nat.mul_pos hA hn).ne'⟩
  exact (h' (Nat.mul_pos (Nat.mul_pos hA hn) hn)).2.2.2

/-- The sample and full-information inequalities in Theorem 1.2. -/
theorem fixed_horizon_bounds :
    ∃ c K ε₀ : ℝ, 0 < c ∧ c ≤ K ∧ 0 < ε₀ ∧ ∀ n : ℕ, 2 ≤ n →
      (c/n ≤ horizonRatio n - optimalCompetitiveRatio ∧
        horizonRatio n - optimalCompetitiveRatio ≤ K/n) ∧
      ∀ ε ∈ Icc (0:ℝ) ε₀,
        budget n ε < ⊤ ∧ feasible n ε (budget n ε).toNat ∧
        c * rate n ε ≤ ((budget n ε).toNat:ℝ) ∧
        ((budget n ε).toNat:ℝ) ≤ K * rate n ε :=
  matching_of_linear fixed_horizon_upper

end ProphetSecretary.FixedHorizon
