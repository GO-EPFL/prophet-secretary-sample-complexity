import ProphetSecretary.FixedHorizon.RuntimeStartup

/-! # Stored preparation and the causal callback

All validation trajectories are evaluated during preparation. The online
callback takes only a prepared state, the observed history, and the
current rank, identity and value. It never reconstructs the training data.
-/

set_option maxHeartbeats 310000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics ProphetSecretary.Analysis

structure Cached (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) where
  pilot : SharedPilot.CountedPreparation ℝ n m
  tags : Fin n → ℝ
  policy : CountedDiscretePreparation ℝ n m J
  fresh : RunSeed n J (PolicySeed n m J lo hJ)
  clocks : Fin n → ℝ
  work : ℕ
  draws : ℕ

variable [NeZero n] [NeZero m]

def cache {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (u : Fin n → ℝ) : Cached n m J lo hJ :=
  let L := learner n m J lo d s width mix shift hJ
  let pilot := SharedPilot.countedRawPrepare (NeZero.pos m) w.1 w.2.1 w.2.2.1
  let y : Input n m J lo hJ := (pilot.displayed,SharedPilot.innerSeed L w)
  let policy := prepare hl hm hJ d s width mix shift y
  let t := sorted u
  ⟨pilot,SharedPilot.onlineTags L w,policy,y.2.2.2,t.1,
    pilot.work+policy.work+t.2+20*(n+1)*(m+1),3*m*n+n+n+innerDraws lo hJ y⟩

def callback {lo : ℝ} {hJ : 0 < J} (hl : lo ∈ Ioc (0:ℝ) (1/4))
    (d s width mix : ℝ) (c : Cached n m J lo hJ)
    (k i : Fin n) (x : ℝ) (H : RankHistory n) : Bool × ℕ :=
  let F := decision lo d s width mix (policyCall n m J lo hl hJ) c.policy.rows c.policy.selected c.fresh
  let a := SharedPilot.countedOnline c.pilot c.tags F (c.clocks k) i x
    (fun j => (H j).map (fun z => (c.clocks z.1,z.2)))
  (a.1,a.2+6*n+4)

theorem callback_eq {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (u : Fin n → ℝ) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    callback hl d s width mix (cache hl hm hJ d s width mix shift w u) k i x H =
      rankDecision hl hm hJ d s width mix shift w (sorted u).1 k i x H := rfl

theorem callback_value {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix : ℝ) {shift : ℝ} (hs : shift ∈ Ico (0:ℝ) (1/2))
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (u : Fin n → ℝ) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    (callback hl d s width mix (cache hl hm hJ d s width mix shift w u) k i x H).1 =
      (rank (full n m J lo d s width mix shift hJ)).policy.decide (w.1,u,w.2) k i x H := by
  exact (rankDecision_value hl hm hJ d s width mix hs w (sorted u).1 k i x H).trans
    (rank_action (full n m J lo d s width mix shift hJ) u w.1 w.2 k i x H).symm

end

end ProphetSecretary.FixedHorizon.Runtime
