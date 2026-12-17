import ProphetSecretary.FixedHorizon.RuntimeProgram
import ProphetSecretary.Analysis.PolynomialWorkBound

/-! # Arithmetic and uniform-draw costs of the three-block learner

The validation scan can recompute every grid point from its prefix.
No sharing assumption is needed to obtain the polynomial estimate.
The seed banks are charged at every available level, even when unused.
-/
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics ProphetSecretary.Probability ProphetSecretary.Analysis

variable [NeZero n] [NeZero m]

def targetBank (n m J : ℕ) [NeZero m] (hJ : 0 < J) :=
  bankBound n m (1/(m:ℝ)) _ (pT m J hJ)

def policyBank (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  bankBound n m (discretePolicyAccuracy m (lo/2)) _ (pP n m J hJ)

def runDraws (lo : ℝ) (hJ : 0 < J) (r : RunSeed n J (PolicySeed n m J lo hJ)) :=
  (∑ a, bankDraws n m (discretePolicyAccuracy m (lo/2)) _ (pP n m J hJ) (r.1.1 a)) + 2

def runBound (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  n*(J+1)*policyBank n m J lo hJ + 2

lemma runDraws_le (lo : ℝ) (hJ : 0 < J) (r : RunSeed n J (PolicySeed n m J lo hJ)) :
    runDraws lo hJ r ≤ runBound n m J lo hJ := by
  have h := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) =>
    bankDraws_le n m (discretePolicyAccuracy m (lo/2)) _ (pP n m J hJ) (r.1.1 a))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  exact Nat.add_le_add_right h 2

def innerDraws (lo : ℝ) (hJ : 0 < J) (w : Input n m J lo hJ) :=
  (∑ j, bankDraws n m (1/(m:ℝ)) _ (pT m J hJ) (w.2.1 j)) +
    (∑ l, (n + runDraws lo hJ (w.2.2.1 l).1.2 + 1)) + runDraws lo hJ w.2.2.2

def innerBound (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  (J+1)*targetBank n m J hJ + m*(n + runBound n m J lo hJ + 1) + runBound n m J lo hJ

lemma innerDraws_le (lo : ℝ) (hJ : 0 < J) (w : Input n m J lo hJ) :
    innerDraws lo hJ w ≤ innerBound n m J lo hJ := by
  have ht := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
    bankDraws_le n m (1/(m:ℝ)) _ (pT m J hJ) (w.2.1 j))
  have hp := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
    Nat.add_le_add_right (Nat.add_le_add_left (runDraws_le lo hJ (w.2.2.1 l).1.2) n) 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at ht hp
  exact Nat.add_le_add (Nat.add_le_add ht hp) (runDraws_le lo hJ w.2.2.2)

def clockTable (u : Fin n → ℝ) : (Fin n → ℝ) × ℕ :=
  let p := countedArrivalOrder u
  (fun i => u (p.1 i), p.2+3*n+2)

omit [NeZero n] in
lemma clockTable_ae (n : ℕ) :
    (fun u => (clockTable u).1) =ᵐ[Instance.clocksLaw n] Instance.sortedClocks := by
  filter_upwards [Instance.clocks_pairwise_distinct] with u hu
  simp only [clockTable,countedArrivalOrder_eq hu,Instance.sortedClocks,if_pos hu]

omit [NeZero n] in
lemma clockTable_law (n : ℕ) :
    (Instance.clocksLaw n).map (fun u => (clockTable u).1) = Instance.sortedTimesLaw n :=
  Measure.map_congr (clockTable_ae n)

def rankDecision {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (v : Fin n → ℝ) (k i : Fin n) (x : ℝ) (H : RankHistory n) : Bool × ℕ :=
  let a := fullDecision hl hm hJ d s width mix shift w (v k) i x
    (fun j => (H j).map (fun z => (v z.1,z.2)))
  (a.1,a.2+6*n+4)

theorem rankDecision_value {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix : ℝ) {shift : ℝ} (hs : shift ∈ Ico (0:ℝ) (1/2))
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (v : Fin n → ℝ) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    (rankDecision hl hm hJ d s width mix shift w v k i x H).1 =
      (full n m J lo d s width mix shift hJ).policy.clockToRank.decide (v,w) k i x H :=
  fullDecision_value hl hm hJ d s width mix hs w _ _ _ _

def prepBound (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  SharedPilot.preparationWorkBound n m +
  fitWork n m J (targetBound n m J hJ) (policyBound n m J lo hJ) +
  (10*(n+1)^2+3*n+2) + 20*(n+1)*(m+1)

def callbackBound (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  decisionWork n m J (policyBound n m J lo hJ) + 15*n + 20 + 6*n + 4

def runBudget (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  prepBound n m J lo hJ + n*callbackBound n m J lo hJ +
    (3*m*n+n+n+innerBound n m J lo hJ)

def execution {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (u : Fin n → ℝ) (k i : Fin n → Fin n) (x : Fin n → ℝ) (H : Fin n → RankHistory n) : ℕ :=
  let L := learner n m J lo d s width mix shift hJ
  let t := clockTable u
  let prep := (SharedPilot.prepareInput (NeZero.pos m) L w).work +
    (prepare hl hm hJ d s width mix shift (data L w)).work + t.2 + 20*(n+1)*(m+1)
  let draws := 3*m*n+n+n+innerDraws lo hJ (data L w)
  prep + (∑ j, (rankDecision hl hm hJ d s width mix shift w t.1 (k j) (i j) (x j) (H j)).2) + draws

theorem execution_le {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < J)
    (d s width mix shift : ℝ)
    (w : SharedPilot.Input m (learner n m J lo d s width mix shift hJ))
    (u : Fin n → ℝ) (k i : Fin n → Fin n) (x : Fin n → ℝ) (H : Fin n → RankHistory n) :
    execution hl hm hJ d s width mix shift w u k i x H ≤ runBudget n m J lo hJ := by
  let L := learner n m J lo d s width mix shift hJ
  have ho : (SharedPilot.prepareInput (NeZero.pos m) L w).work ≤ SharedPilot.preparationWorkBound n m :=
    SharedPilot.countedPrepare_work (NeZero.pos m)
      (fun r i => ((SharedPilot.rawBlocks w.1).1 i r,w.2.1 r i))
      (fun r i => ((SharedPilot.rawBlocks w.1).2 i r,w.2.2.1 r i))
  have hp := prepare_work hl hm hJ d s width mix shift (data L w)
  have ht : (clockTable u).2 ≤ 10*(n+1)^2+3*n+2 :=
    Nat.add_le_add_right (Nat.add_le_add_right (countedArrivalOrder_work u) _) _
  have hb (j : Fin n) :
      (rankDecision hl hm hJ d s width mix shift w (clockTable u).1 (k j) (i j) (x j) (H j)).2 ≤
        callbackBound n m J lo hJ :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (fullDecision_work hl hm hJ d s width mix shift w _ _ _ _) _) _
  have hsum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hb j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add ho hp) ht) _) hsum)
    (Nat.add_le_add_left (innerDraws_le lo hJ (data L w)) _)

end

end ProphetSecretary.FixedHorizon.Runtime
