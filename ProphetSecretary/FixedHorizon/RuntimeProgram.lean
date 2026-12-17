import ProphetSecretary.FixedHorizon.RuntimeCalls
import ProphetSecretary.FixedHorizon.RuntimePrepare
import ProphetSecretary.Statistics.Implementation.SharedPilotCountedOnline
import ProphetSecretary.Model.ClockToRankLaw
import ProphetSecretary.Probability.CountedArrivalOrder

/-! # The explicit program and its correspondence to the learner

The prepared state holds the pilot, the empirical rows after the count
cutoff, and the selected index. Every work bound applies to arbitrary
arithmetic inputs, including coincident clocks and exceptional arrays.
-/
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics ProphetSecretary.Probability

variable [NeZero n] [NeZero m]

abbrev Input (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  Reservoir n (2*m) × Validation.Seed n m (Fin (J+1) → TargetSeed n m J hJ)
    (RunSeed n J (PolicySeed n m J lo hJ))

def prepare {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ) (w : Input n m J lo hJ) : CountedDiscretePreparation ℝ n m J :=
  let raw := trainingAndValidation w.1
  fit lo d s width mix shift (targetCall n m J hm hJ) (policyCall n m J lo hl hJ)
    (reservoirCoordinates.symm raw.1) w.2.1 (Validation.profiles raw.2 w.2.2.1)

def boundedDecision {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ) (w : Input n m J lo hJ)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) : Bool × ℕ :=
  let a := prepare hl hm hJ d s width mix shift w
  decision lo d s width mix (policyCall n m J lo hl hJ) a.rows a.selected w.2.2.2 t i x H

lemma prepare_work {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ) (w : Input n m J lo hJ) :
    (prepare hl hm hJ d s width mix shift w).work ≤
      fitWork n m J (targetBound n m J hJ) (policyBound n m J lo hJ) :=
  fit_work _ _ _ _ _ _ _ _ _ _ _ (targetCall_work hm hJ _) (policyCall_work hl hJ _)

lemma boundedDecision_work {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ) (w : Input n m J lo hJ)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (boundedDecision hl hm hJ d s width mix shift w t i x H).2 ≤
      decisionWork n m J (policyBound n m J lo hJ) := by
  unfold boundedDecision
  dsimp only [prepare]
  rw [fit_rows]
  exact decision_work _ _ _ _ _ _ _ _ _ _ _ _ _ (policyCall_work hl hJ _)

lemma boundedDecision_value {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix : ℝ) {shift : ℝ} (hs : shift ∈ Ico (0:ℝ) (1/2)) (w : Input n m J lo hJ)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (boundedDecision hl hm hJ d s width mix shift w t i x H).1 =
      (learner n m J lo d s width mix shift hJ).policy.decide w t i x H := by
  rcases w with ⟨y,r⟩
  unfold learner
  refine Eq.trans ?_ (Validation.learner_decide (J:=J) _ _ _ _ _ _ y r t i x H).symm
  dsimp only [boundedDecision,prepare,Validation.samplePolicy,Validation.prepare]
  rw [fit_rows,fit_selected _ _ _ _ _ hs,decision_value,policyCall_value,targetCall_value]

/-- The outer program is exactly the shared-pilot learner evaluated at
the stored outcome, including the branch on zero scale. -/
def full (n m J : ℕ) [NeZero n] [NeZero m] (lo d s width mix shift : ℝ)
    (hJ : 0 < J) : Learner n (SharedPilot.sampleBudget m) :=
  SharedPilot.learner (NeZero.pos m) (learner n m J lo d s width mix shift hJ)

def data (L : Learner n (2*m)) (w : SharedPilot.Input m L) :
    Reservoir n (2*m) × L.Seed :=
  ((SharedPilot.prepareInput (NeZero.pos m) L w).displayed, SharedPilot.innerSeed L w)

def fullDecision {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ)) :
    ℝ → Fin n → ℝ → History n → Bool × ℕ :=
  let L := learner n m J lo d s width mix shift hJ
  SharedPilot.countedOnline (SharedPilot.prepareInput (NeZero.pos m) L w) (SharedPilot.onlineTags L w)
    (boundedDecision hl hm hJ d s width mix shift (data L w))

theorem fullDecision_value {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix : ℝ) {shift : ℝ} (hs : shift ∈ Ico (0:ℝ) (1/2))
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (fullDecision hl hm hJ d s width mix shift w t i x H).1 =
      (full n m J lo d s width mix shift hJ).policy.decide w t i x H :=
  SharedPilot.countedOnline_eq_learner (NeZero.pos m) _ w _
    (boundedDecision_value hl hm hJ d s width mix hs (data _ w)) t i x H

theorem fullDecision_work {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (fullDecision hl hm hJ d s width mix shift w t i x H).2 ≤
      decisionWork n m J (policyBound n m J lo hJ) + 15*n + 20 :=
  SharedPilot.countedOnline_work _ _ _ _
    (boundedDecision_work hl hm hJ d s width mix shift (data _ w)) t i x H

theorem full_requests (lo d s width mix shift : ℝ) (hJ : 0 < J)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ)) (i : Fin n) :
    requests (trainingTranscript (full n m J lo d s width mix shift hJ).request w.2 w.1) i ≤ 3*m :=
  SharedPilot.learner_hardBudget (NeZero.pos m) _ w.2 w.1 i

end

end ProphetSecretary.FixedHorizon.Runtime
