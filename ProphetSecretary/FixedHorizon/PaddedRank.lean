import ProphetSecretary.FixedHorizon.PaddedReplay
import ProphetSecretary.FixedHorizon.RuntimeRanks

/-! # Equality with the simulated rank policy and its sample guarantee -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Padded
open ProphetSecretary.Model ProphetSecretary.Statistics ProphetSecretary.Probability
open ProphetSecretary.Model.ZeroSimulation

noncomputable section
variable {n N m k : ℕ}

theorem decision_value (L : Learner (n+N) k) (f : Callback (n+N))
    (y : Reservoir n k) (u : Fin n → ℝ) (r : L.Seed) (z : Fin N → ℝ)
    (hf : ∀ t i x H,(f t i x H).1 =
      L.policy.decide (appendZeroReservoir y,r) t i x H)
    (a i : Fin n) (x : ℝ) (H : RankHistory n) :
    (decision f (Runtime.sorted u).1 z a i x H).answer =
      (Runtime.rank (L.removeZeros (n:=n) (N:=N))).policy.decide (y,u,r,z) a i x H := by
  let v := (Runtime.sorted u).1
  let h := fun j => (H j).map (fun b => (v b.1,b.2))
  rw [Runtime.rank_action, L.removeZeros_policy]
  apply Bool.eq_iff_iff.mpr
  change ((f (v a) (Fin.castAdd N i) x (augmentedHistory h z (v a))).1 &&
      (replay f h z (v a) (dummyOrder z)).answer) = true ↔
    (L.policy.decide (appendZeroReservoir y,r) (v a) (Fin.castAdd N i) x (augmentedHistory h z (v a)) &&
      decide (¬∃ j, z j < v a ∧ L.policy.decide (appendZeroReservoir y,r) (z j)
        (Fin.natAdd n j) 0 (augmentedHistory h z (z j)) = true)) = true
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,replay_value]
  simp only [dummyOrder_all,true_and,hf]

def rankLearner (L : Learner (n+N) k) : RankLearner n k :=
  Runtime.rank (L.removeZeros (n:=n) (N:=N))

theorem reward (L : Learner (n+N) k) (P : Instance n) :
    (rankLearner L).expectedReward P = L.expectedReward (P.appendZeros N) :=
  (Runtime.rank_reward _ _).trans (L.removeZeros_expectedReward P)

theorem guarantees (L : Learner (n+N) k) {ρ : ℝ} (h : L.Guarantees ρ) :
    (Runtime.rank (L.removeZeros (n:=n) (N:=N))).Guarantees ρ := by
  intro P hP
  rw [Runtime.rank_reward]
  exact L.removeZeros_guarantees h P hP

theorem samples (L : Learner (n+N) k) (r : (rankLearner L).Seed) (y : Reservoir n k) (i : Fin n) :
    requests (trainingTranscript (rankLearner L).request r y) i = k :=
  Runtime.rank_requests _ r y i

end

end ProphetSecretary.FixedHorizon.Padded
