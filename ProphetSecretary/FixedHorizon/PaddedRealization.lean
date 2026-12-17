import ProphetSecretary.FixedHorizon.PaddedCost

/-! # The padded linear-budget program on all real arrival ranks

The original program receives the independent auxiliary clocks together
with the sorted times assigned to observed ranks. The number of external
requests is exactly three blocks per real distribution. Each simulated
zero row is generated internally.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Padded
open ProphetSecretary.Model ProphetSecretary.Statistics ProphetSecretary.Probability
open ProphetSecretary.Model.ZeroSimulation

noncomputable section
variable {n N m k : ℕ}


/-- The rank policy, statistical comparison, decision algorithm, call
count, and work bound all refer to the same padded training input. -/
def Realization (n N m : ℕ) [NeZero (n+N)] [NeZero m]
    (lo α s M p b : ℝ) (C k : ℕ) (hm : 2 ≤ m) (hJ : 0 < m*(n+N)) : Prop :=
  let l := n+N
  let d := α/root l
  let width := 8*M*root l
  let shift := b/(l:ℝ)
  let L := Runtime.full l m (m*l) lo d s width p shift hJ
  let A := rankLearner (n:=n) (N:=N) L
  (∀ P : Instance n, A.expectedReward P = L.expectedReward (P.appendZeros N)) ∧
  (∀ (r : A.Seed) (y : Reservoir n (SharedPilot.sampleBudget m)) (i : Fin n),
    requests (trainingTranscript A.request r y) i = 3*m) ∧
  ∃ hl : lo ∈ Ioc (0:ℝ) (1/4),
    (∀ (y : Reservoir n (SharedPilot.sampleBudget m))
        (r : SharedPilot.Seed m (Runtime.learner l m (m*l) lo d s width p shift hJ))
        (u : Fin n → ℝ) (z : Fin N → ℝ) (j i : Fin n) (x : ℝ) (H : RankHistory n),
      let w := paddedInput (n:=n) (N:=N) (Runtime.learner l m (m*l) lo d s width p shift hJ) y r
      let c := Runtime.cache hl hm hJ d s width p shift w (appendClocks u z)
      let a := cachedDecision hl d s width p c (Runtime.sorted u).1 z j i x H
      a.answer = A.policy.decide (y,u,r,z) j i x H ∧ a.calls ≤ N+1) ∧
    (∀ (y : Reservoir n (SharedPilot.sampleBudget m))
        (r : SharedPilot.Seed m (Runtime.learner l m (m*l) lo d s width p shift hJ))
        (u : Fin n → ℝ) (z : Fin N → ℝ) (j i : Fin n → Fin n)
        (x : Fin n → ℝ) (H : Fin n → RankHistory n),
      cost hl hm hJ α s M p b y r u z j i x H ≤ C*(n+N+m+2)^k)

theorem realization {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (α s M p b : ℝ) :
    ∃ C k : ℕ, ∀ (n N m : ℕ) [NeZero (n+N)] [NeZero m] (hm : 2 ≤ m) (hJ : 0 < m*(n+N)),
      b/((n+N:ℕ):ℝ) ∈ Ico (0:ℝ) (1/2) → Realization n N m lo α s M p b C k hm hJ := by
  obtain ⟨C,k,hbudget⟩ := Runtime.Size.complete_polynomial hl
  obtain ⟨D,q,hcost⟩ := envelope_polynomial C k
  refine ⟨D,q,?_⟩
  intro n N m _ _ hm hJ hs
  let l := n+N
  let d := α/root l
  let width := 8*M*root l
  let shift := b/(l:ℝ)
  let L := Runtime.full l m (m*l) lo d s width p shift hJ
  refine ⟨reward (n:=n) (N:=N) L,?_,hl,?_,?_⟩
  · intro r y i
    exact (samples (n:=n) (N:=N) L r y i).trans (SharedPilot.sampleBudget_eq m)
  · intro y r u z j i x H
    let w := paddedInput (n:=n) (N:=N) (Runtime.learner l m (m*l) lo d s width p shift hJ) y r
    exact ⟨cachedDecision_value hl hm hJ d s width p hs y r u z j i x H,
      (cachedDecision_bound hl hm hJ d s width p shift w u z j i x H).2⟩
  · intro y r u z j i x H
    have hh : Runtime.totalBound l m lo hJ ≤ C*(n+N+m+2)^k :=
      hbudget ⟨l,m,NeZero.pos (n+N),hm⟩
    exact (cost_le hl hm hJ α s M p b y r u z j i x H hh).trans (hcost _ (by omega))

end

end ProphetSecretary.FixedHorizon.Padded
