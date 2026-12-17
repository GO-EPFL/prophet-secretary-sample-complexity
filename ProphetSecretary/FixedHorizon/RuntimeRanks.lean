import ProphetSecretary.FixedHorizon.RuntimePolynomial
import ProphetSecretary.Model.RankSeedTransport
import ProphetSecretary.Model.RankLearner

/-! # Generating clocks before the first observation

The rank learner makes a deterministic scan of available sample slots.
A fresh uniform clock array is sorted independently and used only to
translate the current rank and the ranks already observed.
-/

set_option maxHeartbeats 1100000
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics ProphetSecretary.Probability

variable {k : ℕ}

def distinct (u : Fin n → ℝ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (u i = u j → i = j)

lemma distinct_iff (u : Fin n → ℝ) : distinct u = true ↔ Function.Injective u := by
  simp only [distinct,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  exact ⟨fun h _ _ => h _ _, fun h i j => @h i j⟩

def sorted (u : Fin n → ℝ) : (Fin n → ℝ) × ℕ :=
  let a := clockTable u
  (if distinct u then a.1 else fun _ => 0, a.2+5*(n+1)^2+3)

lemma sorted_value (u : Fin n → ℝ) : (sorted u).1 = Instance.sortedClocks u := by
  unfold sorted
  simp only [distinct_iff,Instance.sortedClocks]
  split
  · next h => simp only [clockTable,countedArrivalOrder_eq h]
  · rfl

lemma sorted_work (u : Fin n → ℝ) :
    (sorted u).2 ≤ 10*(n+1)^2+3*n+2+5*(n+1)^2+3 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (countedArrivalOrder_work u) _) _) _) _

def rank (L : Learner n k) : RankLearner n k where
  Seed := (Fin n → ℝ) × L.Seed
  seedLaw := (Instance.clocksLaw n).prod L.seedLaw
  request := firstAvailableRequest k
  measurable_request := measurable_firstAvailableRequest
  decide r h j i x H := L.policy.clockToRank.decide (Instance.sortedClocks r.1,(decodedReservoir h,r.2))
    j i x H
  measurable_decide := by
    let Ω := (((Fin n → ℝ) × L.Seed) × Transcript n) × (Fin n × Fin n × ℝ × RankHistory n)
    have hm : Measurable (fun p : Ω => (Instance.sortedClocks p.1.1.1,
        (decodedReservoir (k:=k) p.1.2,p.1.1.2))) :=
      (Instance.measurable_sortedClocks.comp measurable_fst.fst.fst).prodMk
        ((measurable_decodedReservoir.comp measurable_fst.snd).prodMk measurable_fst.fst.snd)
    exact (L.policy.clockToRank_measurable L.policy_isMeasurable).comp (hm.prodMk measurable_snd)

lemma rank_requests (L : Learner n k) (r : (Fin n → ℝ) × L.Seed) (y : Reservoir n k) (i : Fin n) :
    requests (trainingTranscript (rank L).request r y) i = k :=
  train_firstAvailable_full r y (n*k) [] (by simp [WithinBudget]) (by simp) i

lemma rank_action (L : Learner n k) (u : Fin n → ℝ) (y : Reservoir n k) (r : L.Seed)
    (j i : Fin n) (x : ℝ) (H : RankHistory n) :
    (rank L).policy.decide (y,u,r) j i x H =
      L.policy.clockToRank.decide ((sorted u).1,(y,r)) j i x H := by
  change L.policy.clockToRank.decide (Instance.sortedClocks u,
    (decodedReservoir (trainingTranscript (firstAvailableRequest k) (u,r) y),r)) j i x H = _
  rw [decodedReservoir_firstAvailable_transcript,sorted_value]

def reindex (L : Learner n k) (z : Reservoir n k × ((Fin n → ℝ) × L.Seed)) :=
  (Instance.sortedClocks z.2.1,(z.1,z.2.2))

lemma reindex_law (L : Learner n k) (P : Instance n) :
    MeasurePreserving (reindex L) ((P.reservoirLaw k).prod ((Instance.clocksLaw n).prod L.seedLaw))
      ((Instance.sortedTimesLaw n).prod ((P.reservoirLaw k).prod L.seedLaw)) := by
  let μ := P.reservoirLaw k
  letI : IsProbabilityMeasure μ := P.reservoirLaw_probability k
  let ν := Instance.clocksLaw n
  let ξ := L.seedLaw
  have h0 := (measurePreserving_prodAssoc μ ν ξ).symm MeasurableEquiv.prodAssoc
  have h1 := (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (MeasurePreserving.id ξ)
  have h2 := measurePreserving_prodAssoc ν μ ξ
  have h3 : MeasurePreserving Instance.sortedClocks ν (Instance.sortedTimesLaw n) :=
    ⟨Instance.measurable_sortedClocks,rfl⟩
  exact (h3.prod (MeasurePreserving.id (μ.prod ξ))).comp (h2.comp (h1.comp h0))

theorem rank_reward (L : Learner n k) (P : Instance n) :
    (rank L).expectedReward P = L.expectedReward P := by
  let π := (L.randomizedPolicy P).clockToRank
  let ξ := (P.reservoirLaw k).prod ((Instance.clocksLaw n).prod L.seedLaw)
  letI : IsProbabilityMeasure (P.reservoirLaw k) := P.reservoirLaw_probability k
  letI : IsProbabilityMeasure ξ := by unfold ξ; infer_instance
  have hp := reindex_law L P
  have h := π.pullbackSeed_expectedReward ξ (reindex L) hp.measurable hp P
  refine Eq.trans ?_ (h.trans ((L.randomizedPolicy P).clockToRank_expectedReward P))
  have he : (rank L).policy.decide = (π.rule.pullbackSeed (reindex L)).decide := by
    funext z j i x H
    rcases z with ⟨y,u,r⟩
    exact (rank_action L u y r j i x H).trans (by rw [sorted_value]; rfl)
  have hr : (rank L).policy = π.rule.pullbackSeed (reindex L) := congrArg RankPolicy.mk he
  change (∫ ω : (Fin n → ℝ) × Equiv.Perm (Fin n) × (Reservoir n k × (rank L).Seed),
    (rank L).policy.reward ω.2.2 ω.2.1 ω.1 ∂P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod ξ)) = _
  rw [hr]
  rfl

end

end ProphetSecretary.FixedHorizon.Runtime
