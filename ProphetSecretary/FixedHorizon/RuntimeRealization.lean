import ProphetSecretary.FixedHorizon.RuntimeTotal

/-! # End-to-end realization in the sampling and real-arithmetic model

The same rank learner fills the sample array, produces the online
decisions, and earns the expected reward in the fixed-horizon analysis.
The uniform cost includes initialization and the complete random input.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Statistics ProphetSecretary.Analysis

noncomputable section
namespace Size

local infixl:65 " +ₚ " => HasPolynomialWorkBound.add hN
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

lemma complete_polynomial {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) :
    HasPolynomialWorkBound N (fun x => totalBound x.n x.m lo x.hJ) := by
  let c := HasPolynomialWorkBound.const N
  have ht := target_polynomial.1
  have hp := (policy_polynomial hl).1
  have hu := (c 6 *ₚ (pn +ₚ c 1) +ₚ c 3) +ₚ (ht +ₚ c 109) +ₚ (hp +ₚ c 109) +ₚ
    (c 12 *ₚ pm +ₚ c 9) +ₚ c 50 *ₚ (pn +ₚ pm +ₚ c 2)
  have hs := c 3 *ₚ pm *ₚ pn *ₚ (pn +ₚ c 3) +ₚ c 2 *ₚ pn +ₚ c 3
  exact hu +ₚ hs +ₚ polynomial hl +ₚ c 5 *ₚ (pn +ₚ c 1) ^ₚ 2 +ₚ c 3

end Size

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The comparator is evaluated under the actual instance. Simulation
draws are independent of the training reservoir and of the permutation. -/
def Realization (lo α s M p b : ℝ) (C k : ℕ) (hm : 2 ≤ m) (hJ : 0 < m*n) : Prop :=
  let d := α/root n
  let width := 8*M*root n
  let shift := b/(n:ℝ)
  let L := full n m (m*n) lo d s width p shift hJ
  let A := rank L
  (∀ P : Instance n, A.expectedReward P = L.expectedReward P) ∧
  (∀ (r : A.Seed) (y : Reservoir n (SharedPilot.sampleBudget m)) (i : Fin n),
    requests (trainingTranscript A.request r y) i = 3*m) ∧
  ∃ hl : lo ∈ Ioc (0:ℝ) (1/4),
    (∀ (w : SharedPilot.Input m (learner n m (m*n) lo d s width p shift hJ))
        (u : Fin n → ℝ) (j i : Fin n) (x : ℝ) (H : RankHistory n),
      (callback hl d s width p (cache hl hm hJ d s width p shift w u) j i x H).1 =
        A.policy.decide (w.1,u,w.2) j i x H) ∧
    (∀ (w : SharedPilot.Input m (learner n m (m*n) lo d s width p shift hJ))
        (u : Fin n → ℝ) (j i : Fin n → Fin n) (x : Fin n → ℝ) (H : Fin n → RankHistory n),
      totalCost hl hm hJ α s M p b w u j i x H ≤ C*(n+m+2)^k)

theorem realization {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (α s M p b : ℝ) :
    ∃ C k : ℕ, ∀ (n m : ℕ) [NeZero n] [NeZero m] (hm : 2 ≤ m) (hJ : 0 < m*n),
      b/(n:ℝ) ∈ Ico (0:ℝ) (1/2) → Realization (n:=n) (m:=m) lo α s M p b C k hm hJ := by
  obtain ⟨C,k,h⟩ := Size.complete_polynomial hl
  refine ⟨C,k,?_⟩
  intro n m _ _ hm hJ hs
  let L := full n m (m*n) lo (α/root n) s (8*M*root n) p (b/n) hJ
  refine ⟨rank_reward L,?_,hl,callback_value hl hm hJ _ _ _ _ hs,?_⟩
  · intro r y i
    exact (rank_requests L r y i).trans (SharedPilot.sampleBudget_eq m)
  · intro w u j i x H
    exact (totalCost_le hl hm hJ α s M p b w u j i x H).trans (h ⟨n,m,NeZero.pos n,hm⟩)

end

end ProphetSecretary.FixedHorizon.Runtime
