import ProphetSecretary.FixedHorizon.PaddedEnvelope
import ProphetSecretary.FixedHorizon.PaddedProgram
import ProphetSecretary.FixedHorizon.RuntimeRealization

/-! # Work for all real observations after a single padded preparation

The sorting cost for the real clocks is charged separately. The padded
cache reserves one clock per identity, including all dummy clocks.
Dummy samples are constants, and the request scan visits only real rows.
-/

set_option maxHeartbeats 240000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Padded
open ProphetSecretary.Model ProphetSecretary.Statistics ProphetSecretary.Probability
open ProphetSecretary.Model.ZeroSimulation

noncomputable section
variable {n N m k : ℕ}

open ProphetSecretary.Analysis

variable [NeZero (n+N)] [NeZero m]

local notation "ℓ" => (n+N)

def cost {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < m*ℓ)
    (α s M p b : ℝ) (y : Reservoir n (SharedPilot.sampleBudget m))
    (r : SharedPilot.Seed m (Runtime.learner ℓ m (m*ℓ) lo (α/root ℓ) s (8*M*root ℓ) p (b/((n+N:ℕ):ℝ)) hJ))
    (u : Fin n → ℝ) (z : Fin N → ℝ) (j i : Fin n → Fin n)
    (x : Fin n → ℝ) (H : Fin n → RankHistory n) : ℕ :=
  let init := Runtime.startup ℓ m lo α M b hl hm hJ
  let L := Runtime.learner ℓ m (m*ℓ) lo (α/root ℓ) s (8*M*root ℓ) p (b/((n+N:ℕ):ℝ)) hJ
  let w := paddedInput (n:=n) (N:=N) L y r
  let c := Runtime.cache hl hm hJ (α/root ℓ) s (8*M*root ℓ) p (b/((n+N:ℕ):ℝ)) w (appendClocks u z)
  let v := Runtime.sorted u
  let work := ∑ l, (cachedDecision hl (α/root ℓ) s (8*M*root ℓ) p c v.1 z
    (j l) (i l) (x l) (H l)).work
  (init.work + Runtime.sampleWork n m + c.work + c.draws) + v.2 + 12*(ℓ+1)*(m+1) + work

private lemma setup_le {i a b c w r B : ℕ} (h : i+a+c+w+r ≤ B) (ha : b ≤ a) :
    i+b+c+r ≤ B := by omega

private lemma sample_le (n N m : ℕ) :
    Runtime.sampleWork n m ≤ Runtime.sampleWork (n+N) m := by
  unfold Runtime.sampleWork
  have hn : n ≤ n+N := Nat.le_add_right _ _
  gcongr

private lemma callback_le (l m : ℕ) [NeZero l] [NeZero m] (lo : ℝ) (hJ : 0 < m*l) :
    Runtime.callbackBound l m (m*l) lo hJ ≤ Runtime.totalBound l m lo hJ := by
  have h := Nat.le_mul_of_pos_left (Runtime.callbackBound l m (m*l) lo hJ) (NeZero.pos l)
  unfold Runtime.totalBound Runtime.runBudget
  omega

theorem cost_le {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < m*ℓ)
    (α s M p b : ℝ) (y : Reservoir n (SharedPilot.sampleBudget m))
    (r : SharedPilot.Seed m (Runtime.learner ℓ m (m*ℓ) lo (α/root ℓ) s (8*M*root ℓ) p (b/((n+N:ℕ):ℝ)) hJ))
    (u : Fin n → ℝ) (z : Fin N → ℝ) (j i : Fin n → Fin n)
    (x : Fin n → ℝ) (H : Fin n → RankHistory n) {B : ℕ}
    (hB : Runtime.totalBound ℓ m lo hJ ≤ B) :
    cost hl hm hJ α s M p b y r u z j i x H ≤ envelope (ℓ+m+2) B := by
  let d := α/root ℓ
  let width := 8*M*root ℓ
  let shift := b/((n+N:ℕ):ℝ)
  let L := Runtime.learner ℓ m (m*ℓ) lo d s width p shift hJ
  let w := paddedInput (n:=n) (N:=N) L y r
  have hb (l : Fin n) := (cachedDecision_bound hl hm hJ d s width p shift w u z
    (j l) (i l) (x l) (H l)).1
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hb l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  have ht := (Runtime.totalCost_le hl hm hJ α s M p b w (appendClocks u z) id id
    (fun _ => 0) (fun _ _ => none)).trans hB
  simp only [Runtime.totalCost] at ht
  exact envelope_le (n:=n) (N:=N) ((callback_le ℓ m lo hJ).trans hB) (m:=m) rfl
    (setup_le ht (sample_le n N m)) (Runtime.sorted_work u) hsum

end

end ProphetSecretary.FixedHorizon.Padded
