import ProphetSecretary.FixedHorizon.RuntimeResources
import ProphetSecretary.Statistics.CalibratedPolynomialWork
import ProphetSecretary.Statistics.DiscreteClockScales

/-! # A polynomial uniform in the horizon and sample budget -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

open ProphetSecretary.Statistics ProphetSecretary.Probability ProphetSecretary.Analysis

structure Size where
  n : ℕ
  m : ℕ
  hn : 0 < n
  hm : 2 ≤ m

namespace Size

instance (x : Size) : NeZero x.n := ⟨x.hn.ne'⟩
instance (x : Size) : NeZero x.m := ⟨by have := x.hm; omega⟩
def J (x : Size) := x.m*x.n
lemma hJ (x : Size) : 0 < x.J := Nat.mul_pos (NeZero.pos x.m) x.hn
def N (x : Size) := x.n+x.m+2
lemma hN (x : Size) : 0 < x.N := by unfold N; omega

local infixl:65 " +ₚ " => HasPolynomialWorkBound.add hN
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

lemma pn : HasPolynomialWorkBound N n := (HasPolynomialWorkBound.size N).of_le (by intro x; unfold N; omega)
lemma pm : HasPolynomialWorkBound N m := (HasPolynomialWorkBound.size N).of_le (by intro x; unfold N; omega)
lemma pJ : HasPolynomialWorkBound N J := pm *ₚ pn

lemma tree_polynomial (h : Size → ℝ) (hh : ∀ x, h x ∈ Ioo (0:ℝ) 1) {A : ℝ} (hA : 0 ≤ A)
    (hi : ∀ x, (h x)⁻¹ ≤ A*((x.m:ℝ)+1)^3) :
    HasPolynomialWorkBound N (fun x => 13 ^ calibrationKeyPlannerLevel x.m (h x)) := by
  apply HasPolynomialWorkBound.of_real_bound (1728*((4:ℝ)^8*2^32*A)^5) 175
  intro x
  have hb := calibrationWeightBound_ge_one (m:=x.m)
  have hl := countedSixSampleLevel_tree_factor hb (hh x) (sixSamplePrecision_exists hb (hh x))
  have hp : (13:ℝ)^calibrationKeyPlannerLevel x.m (h x) ≤ 1728*(calibrationWeightBound x.m/h x)^5 := by
    unfold calibrationKeyPlannerLevel scalarKeyLevel
    rw [dif_pos (sixSamplePrecision_exists hb (hh x))]
    exact hl
  have hr : calibrationWeightBound x.m / h x ≤
      ((4:ℝ)^8*2^32*A)*((x.m:ℝ)+1)^35 := by
    rw [div_eq_mul_inv]
    apply (mul_le_mul (calibrationWeightBound_poly x.m) (hi x) (inv_pos.mpr (hh x).1).le
      (by positivity)).trans_eq
    rw [show (35:ℕ)=32+3 by decide,pow_add]
    ac_rfl
  have hs : (x.m:ℝ)+1 ≤ (x.N:ℝ) := by
    unfold N
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) x.n]
  have hv := pow_le_pow_left₀ (show 0 ≤ calibrationWeightBound x.m / h x from
    div_nonneg (zero_le_one.trans hb) (hh x).1.le) hr 5
  rw [mul_pow,←pow_mul,show (35:ℕ)*5=175 by decide] at hv
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hp.trans ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1728)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)))

lemma call_polynomial (h p : Size → ℝ) (hp : ∀ x, p x ∈ Ioo (0:ℝ) 1)
    (hR : HasPolynomialWorkBound N (fun x => 13 ^ calibrationKeyPlannerLevel x.m (h x)))
    (hC : HasPolynomialWorkBound N (fun x => copies (p x) (hp x))) :
    HasPolynomialWorkBound N (fun x => queryBound x.n x.m (h x) (p x) (hp x)) ∧
    HasPolynomialWorkBound N (fun x => bankBound x.n x.m (h x) (p x) (hp x)) := by
  let c := HasPolynomialWorkBound.const N
  have hr : HasPolynomialWorkBound N (fun x => calibrationKeyPlannerLevel x.m (h x)) := by
    apply hR.of_le
    intro x
    exact (Nat.le_of_lt (Nat.lt_two_pow_self (n:=calibrationKeyPlannerLevel x.m (h x)))).trans
      (Nat.pow_le_pow_left (by decide) _)
  have hPrimitive := c 200 *ₚ (pn +ₚ pm +ₚ c 1) +ₚ c 1
  constructor
  · exact (c 46 *ₚ (pn +ₚ c 1) *ₚ (pm +ₚ c 1)) +ₚ (c 80 *ₚ (pn +ₚ c 1)) +ₚ
      (hC *ₚ (c 100 *ₚ hPrimitive *ₚ hR +ₚ c 3)) +ₚ (c 10 *ₚ (hC +ₚ c 1) ^ₚ 2) +ₚ
      c 3 *ₚ hr +ₚ c 31 +ₚ (pn +ₚ c 1) ^ₚ 2 +ₚ c 3
  · exact (hr +ₚ c 1) *ₚ (hC *ₚ (c 2 *ₚ pn *ₚ hR))

lemma target_polynomial :
    HasPolynomialWorkBound N (fun x => targetBound x.n x.m x.J x.hJ) ∧
    HasPolynomialWorkBound N (fun x => targetBank x.n x.m x.J x.hJ) := by
  let c := HasPolynomialWorkBound.const N
  apply call_polynomial (fun x => 1/(x.m:ℝ)) (fun x => discreteTargetFailureBudget x.m x.J)
    (fun x => pT x.m x.J x.hJ)
  · apply tree_polynomial _ (fun x => inverseSampleAccuracy_mem x.m x.hm) (A:=1) zero_le_one
    intro x
    rw [targetAccuracy_inv,one_mul]
    have h := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) x.m] : 1 ≤ (x.m:ℝ)+1)
      (show (1:ℕ)≤3 by decide)
    simpa only [pow_one] using (le_trans (by simp : (x.m:ℝ) ≤ ((x.m:ℝ)+1)^1) h)
  · apply (c 2 *ₚ (pm ^ₚ 2 *ₚ (pJ +ₚ c 1)) +ₚ c 1).of_le
    intro x
    let D := x.m^2*(x.J+1)
    have hD : 0 < D := by have := x.hJ; have := NeZero.pos x.m; unfold D; positivity
    have he : discreteTargetFailureBudget x.m x.J = 1/(D:ℝ) := by simp [D,discreteTargetFailureBudget]
    exact (show ∀ (p : ℝ) (h : p ∈ Ioo (0:ℝ) 1), p = 1/(D:ℝ) → copies p h ≤ 2*D+1 from by
      rintro _ h rfl
      exact confidenceCopyCount_inv_le D _ hD) _ _ he

lemma policy_polynomial {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) :
    HasPolynomialWorkBound N (fun x => policyBound x.n x.m x.J lo x.hJ) ∧
    HasPolynomialWorkBound N (fun x => policyBank x.n x.m x.J lo x.hJ) := by
  let c := HasPolynomialWorkBound.const N
  apply call_polynomial (fun x => discretePolicyAccuracy x.m (lo/2))
    (fun x => discretePolicyFailureBound x.n x.m x.J) (fun x => pP x.n x.m x.J x.hJ)
  · have hlo := half_pos hl.1
    apply tree_polynomial _ (fun x => discretePolicyAccuracy_mem x.m (NeZero.pos x.m) hlo
      (by linarith only [hl.2])) (A:=25/(lo/2)) (by positivity)
    exact fun _ => discretePolicyAccuracy_inv_polynomial hlo
  · apply (c 2 *ₚ (pm ^ₚ 2 *ₚ pn *ₚ (pJ +ₚ c 1)) +ₚ c 1).of_le
    intro x
    exact policyConfidenceCount_le x.n x.m x.J _ x.hn (NeZero.pos x.m)

lemma polynomial {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) :
    HasPolynomialWorkBound N (fun x => runBudget x.n x.m x.J lo x.hJ) := by
  let c := HasPolynomialWorkBound.const N
  obtain ⟨ht,hbt⟩ := target_polynomial
  obtain ⟨hp,hbp⟩ := policy_polynomial hl
  have hd := pn *ₚ (pm +ₚ c 4) +ₚ c 10 +ₚ (pJ +ₚ c 1) *ₚ (hp +ₚ c 2) +ₚ
    c 12 *ₚ pn +ₚ c 16 *ₚ (pJ +ₚ c 1) +ₚ c 32
  have htime := c 1 +ₚ pn *ₚ (hd +ₚ c 10 *ₚ pn +ₚ c 5 +ₚ c 3)
  have hcat := c 7 *ₚ (pJ +ₚ c 1) +ₚ c 3 +ₚ (pJ +ₚ c 1) *ₚ (htime +ₚ c 3)
  have hfit := c 12 *ₚ pm +ₚ c 9 +ₚ c 20 *ₚ (pn +ₚ c 1) *ₚ (pm +ₚ c 1) +ₚ
    c 100 *ₚ (pn +ₚ c 1) ^ₚ 2 *ₚ (pm +ₚ c 1) ^ₚ 2 +ₚ ((pJ +ₚ c 1) *ₚ (ht +ₚ c 11) +ₚ c 3) +ₚ
    pm *ₚ (hcat +ₚ c 5) +ₚ (c 8 *ₚ (pm +ₚ c 1) ^ₚ 2 +ₚ c 4 *ₚ pm +ₚ c 7) +ₚ
    c 12 *ₚ (pn +ₚ c 1) *ₚ (pm +ₚ c 1) +ₚ c 12 *ₚ (pJ +ₚ c 1) +ₚ c 20
  have houter := c 32 *ₚ (pm +ₚ c 1) ^ₚ 2 +ₚ c 32 *ₚ (pm +ₚ c 1) *ₚ (pn +ₚ c 1) +ₚ
    c 32 +ₚ c 30 *ₚ pn *ₚ pm +ₚ c 4
  have hprep := houter +ₚ hfit +ₚ (c 10 *ₚ (pn +ₚ c 1) ^ₚ 2 +ₚ c 3 *ₚ pn +ₚ c 2) +ₚ
    c 20 *ₚ (pn +ₚ c 1) *ₚ (pm +ₚ c 1)
  have hrun := pn *ₚ (pJ +ₚ c 1) *ₚ hbp +ₚ c 2
  have hin := (pJ +ₚ c 1) *ₚ hbt +ₚ pm *ₚ (pn +ₚ hrun +ₚ c 1) +ₚ hrun
  exact hprep +ₚ pn *ₚ (hd +ₚ c 15 *ₚ pn +ₚ c 20 +ₚ c 6 *ₚ pn +ₚ c 4) +ₚ
    (c 3 *ₚ pm *ₚ pn +ₚ pn +ₚ pn +ₚ hin)

end Size

theorem polynomial_hard_resources {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) :
    ∃ C b : ℕ, ∀ (n m : ℕ) [NeZero n] [NeZero m] (hm : 2 ≤ m) (hJ : 0 < m*n)
      (d s width mix shift : ℝ)
      (w : SharedPilot.Input m (learner n m (m*n) lo d s width mix shift hJ))
      (u : Fin n → ℝ) (k i : Fin n → Fin n) (x : Fin n → ℝ) (H : Fin n → RankHistory n),
      execution hl hm hJ d s width mix shift w u k i x H ≤ C*(n+m+2)^b := by
  obtain ⟨C,b,h⟩ := Size.polynomial hl
  refine ⟨C,b,?_⟩
  intro n m _ _ hm hJ d s width mix shift w u k i x H
  exact (execution_le hl hm hJ d s width mix shift w u k i x H).trans (h ⟨n,m,NeZero.pos n,hm⟩)

end

end ProphetSecretary.FixedHorizon.Runtime
