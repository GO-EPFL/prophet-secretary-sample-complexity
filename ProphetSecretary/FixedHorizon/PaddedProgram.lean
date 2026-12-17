import ProphetSecretary.FixedHorizon.PaddedRank
import ProphetSecretary.FixedHorizon.RuntimeCache

/-! # One preparation for all virtual calls

The full learner is prepared on the padded training array. Its stored
pilot, fitted policy and fresh random tape are shared across all calls.
The separate clock table assigns times to the real arrival ranks.
-/

set_option maxHeartbeats 750000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Padded
open ProphetSecretary.Model ProphetSecretary.Statistics ProphetSecretary.Probability
open ProphetSecretary.Model.ZeroSimulation

noncomputable section
variable {n N m k : ℕ}

open ProphetSecretary.Statistics.Calibration
variable [NeZero (n+N)] [NeZero m] {J : ℕ}

def cachedClock {lo : ℝ} {hJ : 0 < J} (hl : lo ∈ Ioc (0:ℝ) (1/4))
    (d s width p : ℝ) (c : Runtime.Cached (n+N) m J lo hJ) : Callback (n+N) :=
  SharedPilot.countedOnline c.pilot c.tags
    (Runtime.decision lo d s width p (Runtime.policyCall (n+N) m J lo hl hJ)
      c.policy.rows c.policy.selected c.fresh)

def cachedDecision {lo : ℝ} {hJ : 0 < J} (hl : lo ∈ Ioc (0:ℝ) (1/4))
    (d s width p : ℝ) (c : Runtime.Cached (n+N) m J lo hJ)
    (v : Fin n → ℝ) (z : Fin N → ℝ) (j i : Fin n) (x : ℝ) (H : RankHistory n) : Result :=
  decision (cachedClock (n:=n) (N:=N) hl d s width p c) v z j i x H

def paddedInput (L : Learner (n+N) (2*m)) (y : Reservoir n (SharedPilot.sampleBudget m))
    (r : SharedPilot.Seed m L) : SharedPilot.Input m L :=
  (appendZeroReservoir y,r)

lemma cachedClock_eq {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width p shift : ℝ)
    (w : SharedPilot.Input m (Runtime.learner (n+N) m J lo d s width p shift hJ))
    (u : Fin (n+N) → ℝ) :
    cachedClock (n:=n) (N:=N) hl d s width p (Runtime.cache hl hm hJ d s width p shift w u) =
      Runtime.fullDecision hl hm hJ d s width p shift w := rfl

theorem cachedDecision_value {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width p : ℝ) {shift : ℝ} (hs : shift ∈ Ico (0:ℝ) (1/2))
    (y : Reservoir n (SharedPilot.sampleBudget m))
    (r : SharedPilot.Seed m (Runtime.learner (n+N) m J lo d s width p shift hJ))
    (u : Fin n → ℝ) (z : Fin N → ℝ) (j i : Fin n) (x : ℝ) (H : RankHistory n) :
    let L := Runtime.full (n+N) m J lo d s width p shift hJ
    let w := paddedInput (n:=n) (N:=N) (Runtime.learner (n+N) m J lo d s width p shift hJ) y r
    let c := Runtime.cache hl hm hJ d s width p shift w (appendClocks u z)
    (cachedDecision hl d s width p c (Runtime.sorted u).1 z j i x H).answer =
      (rankLearner (n:=n) (N:=N) L).policy.decide (y,u,r,z) j i x H := by
  let L := Runtime.full (n+N) m J lo d s width p shift hJ
  let w := paddedInput (n:=n) (N:=N) (Runtime.learner (n+N) m J lo d s width p shift hJ) y r
  dsimp only [cachedDecision]
  rw [cachedClock_eq]
  exact decision_value L _ y u r z (Runtime.fullDecision_value hl hm hJ d s width p hs w) j i x H

theorem cachedDecision_bound {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width p shift : ℝ)
    (w : SharedPilot.Input m (Runtime.learner (n+N) m J lo d s width p shift hJ))
    (u : Fin n → ℝ) (z : Fin N → ℝ) (j i : Fin n) (x : ℝ) (H : RankHistory n) :
    let c := Runtime.cache hl hm hJ d s width p shift w (appendClocks u z)
    let a := cachedDecision hl d s width p c (Runtime.sorted u).1 z j i x H
    a.work ≤ callbackCost n N (Runtime.callbackBound (n+N) m J lo hJ) ∧ a.calls ≤ N+1 := by
  dsimp only [cachedDecision]
  rw [cachedClock_eq]
  apply decision_bound
  intro t l v h
  exact (Runtime.fullDecision_work hl hm hJ d s width p shift w t l v h).trans
    ((Nat.le_add_right _ (6*(n+N))).trans (Nat.le_add_right _ 4))

end

end ProphetSecretary.FixedHorizon.Padded
