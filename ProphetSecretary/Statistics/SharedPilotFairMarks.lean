import ProphetSecretary.Statistics.SharedPilotMarkCoupling
import ProphetSecretary.Probability.FairBitUniform
import ProphetSecretary.Model.PolicySeedTransport
import ProphetSecretary.Model.ComputedSampling

/-!
# Finite-bit marks for the shared pilot

The same outer policy can be run from a flat continuous, grid-index,
or fair-bit seed. Product-law transport identifies the grid-index law.
-/

open MeasureTheory Set Filter
open scoped Classical

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n m : ℕ}

abbrev MarkArray (n m : ℕ) (K : Type) := Fin (markSlots n m) → K

noncomputable def markPolicy {E : Type} (hm : 1≤m) (L : Learner n (2*m))
    (decode : E → MarkArray n m ℝ) :
    Policy (Reservoir n (sampleBudget m) × (E × L.Seed)) n :=
  (policy hm L).pullbackSeed (fun q =>
    (q.1,seedFromMarks L (unpackMarks (decode q.2.1)) q.2.2))

lemma measurable_markPolicy {E : Type} [MeasurableSpace E]
    (hm : 1≤m) (L : Learner n (2*m))
    (decode : E → MarkArray n m ℝ) (hd : Measurable decode) :
    (markPolicy hm L decode).IsMeasurable := by
  have hp := (seedFromMarks_measurePreserving L).measurable
  have hu := (unpackMarks_measurePreserving n m).measurable.comp hd
  exact (policy hm L).pullbackSeed_measurable (policy_isMeasurable hm L)
    (measurable_fst.prodMk (hp.comp ((hu.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))))

noncomputable def markedLearner {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hm : 1≤m) (L : Learner n (2*m)) (decode : E → MarkArray n m ℝ) (hd : Measurable decode) :
    Learner n (sampleBudget m) :=
  Learner.ofComputedSamplePolicy (E × L.Seed) (ν.prod L.seedLaw)
    (markPolicy hm L decode) (measurable_markPolicy hm L decode hd)

lemma markedLearner_decide {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hm : 1≤m) (L : Learner n (2*m)) (decode : E → MarkArray n m ℝ) (hd : Measurable decode)
    (y : Reservoir n (sampleBudget m)) (u : E) (s : L.Seed)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (markedLearner ν hm L decode hd).policy.decide (y,(u,s)) t i x H =
      (policy hm L).decide (y,seedFromMarks L (unpackMarks (decode u)) s) t i x H :=
  Learner.ofComputedSamplePolicy_decide _ _ _ _ y (u,s) t i x H

lemma markedLearner_transport {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : 1≤m) (L : Learner n (2*m)) (g : E → F) (hg : MeasurePreserving g μ ν)
    (decode : F → MarkArray n m ℝ) (hd : Measurable decode) (P : Instance n) :
    (markedLearner μ hm L (decode ∘ g) (hd.comp hg.measurable)).expectedReward P =
      (markedLearner ν hm L decode hd).expectedReward P := by
  let π := (markedLearner ν hm L decode hd).randomizedPolicy P
  let ρ := (markedLearner μ hm L (decode ∘ g) (hd.comp hg.measurable)).randomizedPolicy P
  let mapSeed : ρ.Seed → π.Seed := Prod.map id (Prod.map g id)
  have h := (MeasurePreserving.id (P.reservoirLaw (sampleBudget m))).prod
    (hg.prod (MeasurePreserving.id L.seedLaw))
  let σ := π.pullbackSeed ρ.seedLaw mapSeed h.measurable
  have hRule : σ.rule=ρ.rule := by
    apply congrArg Policy.mk
    funext q t i x H
    obtain ⟨y,u,s⟩ := q
    exact (markedLearner_decide ν hm L decode hd y (g u) s t i x H).trans
      (markedLearner_decide μ hm L (decode ∘ g) (hd.comp hg.measurable) y u s t i x H).symm
  have hReward : ρ.expectedReward P=σ.expectedReward P := by
    change (∫ ω : ρ.World, ρ.rule.reward ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw ρ.seedLaw) =
      ∫ ω : ρ.World, σ.rule.reward ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw ρ.seedLaw
    rw [hRule]
    rfl
  exact hReward.trans (π.pullbackSeed_expectedReward ρ.seedLaw mapSeed h.measurable h P)

lemma markedLearner_uniform_reward (hm : 1≤m) (L : Learner n (2*m)) (P : Instance n) :
    (markedLearner (Instance.clocksLaw (n*(sampleBudget m+1))) hm L id
      measurable_id).expectedReward P = (learner hm L).expectedReward P := by
  let V := Instance.clocksLaw (markSlots n m)
  letI : IsProbabilityMeasure V := Instance.clocksLaw_probability
  let π := (learner hm L).randomizedPolicy P
  let ρ := (markedLearner V hm L id measurable_id).randomizedPolicy P
  let f : ρ.Seed → π.Seed := fun q =>
    (q.1,seedFromMarks L (unpackMarks q.2.1) q.2.2)
  have hUnpack : MeasurePreserving (unpackMarks (n := n) (m := m) (K := ℝ))
      V (marksLaw n m) := unpackMarks_measurePreserving n m
  have hPack := (seedFromMarks_measurePreserving L).comp
    (hUnpack.prod (MeasurePreserving.id L.seedLaw))
  have h : MeasurePreserving f ρ.seedLaw π.seedLaw :=
    (MeasurePreserving.id (P.reservoirLaw (sampleBudget m))).prod hPack
  let σ := π.pullbackSeed ρ.seedLaw f h.measurable
  have hRule : σ.rule=ρ.rule := by
    apply congrArg Policy.mk
    funext q t i x H
    obtain ⟨y,u,s⟩ := q
    exact (learner_decide hm L (y,seedFromMarks L (unpackMarks u) s) t i x H).trans
      (markedLearner_decide V hm L id measurable_id y u s t i x H).symm
  have hReward : ρ.expectedReward P=σ.expectedReward P := by
    change (∫ ω : ρ.World, ρ.rule.reward ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw ρ.seedLaw) =
      ∫ ω : ρ.World, σ.rule.reward ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw ρ.seedLaw
    rw [hRule]
    rfl
  exact hReward.trans (π.pullbackSeed_expectedReward ρ.seedLaw f h.measurable h P)

noncomputable def fairMarkDecoder (b : ℕ) (bits : MarkArray n m (Fin b → Bool)) :
    MarkArray n m ℝ := fun j => gridPoint (2^b) (fairBitsIndex b (bits j))

noncomputable def fairMarkLearner (hm : 1≤m) (L : Learner n (2*m)) (b : ℕ) :
    Learner n (sampleBudget m) :=
  markedLearner (Measure.pi (fun _ : Fin (n*(sampleBudget m+1)) => fairBitVectorLaw b)) hm L
    (fairMarkDecoder b) (measurable_of_countable _)

lemma fairMarkLearner_reward_eq_rounded (hm : 1≤m) (L : Learner n (2*m)) (b : ℕ)
    (P : Instance n) :
    (fairMarkLearner hm L b).expectedReward P =
      (markedLearner (Instance.clocksLaw (n*(sampleBudget m+1))) hm L
        (fun u i => uniformGridRound (2^b) (by positivity) (u i))
        (measurable_pi_lambda _ (fun i => (measurable_uniformGridRound (2^b) (by positivity)).comp
          (measurable_pi_apply i)))).expectedReward P := by
  let M := n*(sampleBudget m+1)
  let decode : (Fin M → Fin (2^b)) → MarkArray n m ℝ := fun u i => gridPoint (2^b) (u i)
  have hd : Measurable decode := measurable_of_countable _
  have hf := markedLearner_transport _ _ hm L _ (measurePreserving_fairIndexVector M b) decode hd P
  have hc := markedLearner_transport _ _ hm L _ (measurePreserving_gridIndexVector M (2^b) (by positivity))
    decode hd P
  exact hf.trans hc.symm

end ProphetSecretary.Statistics.SharedPilot
