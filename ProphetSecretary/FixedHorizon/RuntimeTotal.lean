import ProphetSecretary.FixedHorizon.RuntimeCache

/-! # The full cost of a run, including startup, training, sorting and online decisions -/

set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Statistics ProphetSecretary.Analysis

noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

private lemma add_overhead {a b c d e f g h r w : ℕ}
    (ha : a ≤ b) (hc : c ≤ d+r+3) (he : e ≤ f) (hg : g ≤ h) :
    a+w+c+e+g ≤ b+w+(d+f+h)+r+3 := by omega

private lemma prep_sum {a b c d e f g r : ℕ}
    (ha : a ≤ b) (hc : c ≤ d) (he : e ≤ f+r+3) :
    a+c+e+g ≤ b+d+f+g+r+3 := by omega

def totalCost {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < m*n)
    (α s M mix b : ℝ)
    (w : SharedPilot.Input m (learner n m (m*n) lo (α/root n) s (8*M*root n) mix (b/n) hJ))
    (u : Fin n → ℝ) (k i : Fin n → Fin n) (x : Fin n → ℝ) (H : Fin n → RankHistory n) :=
  let init := startup n m lo α M b hl hm hJ
  let c := cache hl hm hJ (α/root n) s (8*M*root n) mix (b/n) w u
  let cost := ∑ j, (callback hl (α/root n) s (8*M*root n) mix c (k j) (i j) (x j) (H j)).2
  init.work + sampleWork n m + c.work + cost + c.draws

def totalBound (n m : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < m*n) :=
  startupBound n m lo hJ + sampleWork n m + runBudget n m (m*n) lo hJ + 5*(n+1)^2+3

theorem totalCost_le {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < m*n)
    (α s M mix b : ℝ)
    (w : SharedPilot.Input m (learner n m (m*n) lo (α/root n) s (8*M*root n) mix (b/n) hJ))
    (u : Fin n → ℝ) (k i : Fin n → Fin n) (x : Fin n → ℝ) (H : Fin n → RankHistory n) :
    totalCost hl hm hJ α s M mix b w u k i x H ≤ totalBound n m lo hJ := by
  let d := α/root n
  let width := 8*M*root n
  let shift := b/(n:ℝ)
  let L := learner n m (m*n) lo d s width mix shift hJ
  let c := cache hl hm hJ d s width mix shift w u
  have hinit := startup_work n m lo α M b hl hm hJ
  have ho : (SharedPilot.prepareInput (NeZero.pos m) L w).work ≤ SharedPilot.preparationWorkBound n m :=
    SharedPilot.countedPrepare_work (NeZero.pos m)
      (fun r i => ((SharedPilot.rawBlocks w.1).1 i r,w.2.1 r i))
      (fun r i => ((SharedPilot.rawBlocks w.1).2 i r,w.2.2.1 r i))
  have hp := prepare_work hl hm hJ d s width mix shift (data L w)
  have hcache : c.work ≤ prepBound n m (m*n) lo hJ + 5*(n+1)^2+3 := by
    change (SharedPilot.prepareInput (NeZero.pos m) L w).work +
      (prepare hl hm hJ d s width mix shift (data L w)).work + (sorted u).2 + 20*(n+1)*(m+1) ≤ _
    exact prep_sum ho hp (sorted_work u)
  have hb (j : Fin n) : (callback hl d s width mix c (k j) (i j) (x j) (H j)).2 ≤
      callbackBound n m (m*n) lo hJ :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (fullDecision_work hl hm hJ d s width mix shift w _ _ _ _) _) _
  have hsum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hb j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  have hdraw : c.draws ≤ 3*m*n+n+n+innerBound n m (m*n) lo hJ :=
    Nat.add_le_add_left (innerDraws_le lo hJ (data L w)) _
  exact add_overhead (w:=sampleWork n m) hinit hcache hsum hdraw

end

end ProphetSecretary.FixedHorizon.Runtime
