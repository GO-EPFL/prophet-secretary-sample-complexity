import ProphetSecretary.Statistics.DiscretePreparationStatistics
import ProphetSecretary.Statistics.DiscreteClockConfidence
import ProphetSecretary.Model.RankOutcomeAgreement
import ProphetSecretary.Model.RankToClockLaw
import ProphetSecretary.Model.ClockToRankLaw

/-!
# Fresh rank execution of a discrete prepared policy

The sorted numerical timestamps may be rounded while the exogenous arrival
order and all identities in the history are retained. The resulting reward
and reach equal those of the policy-only clock adjustment.
-/

open MeasureTheory Set

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

variable {n m J : ℕ} {PSeed : Type} [MeasurableSpace PSeed]

/-- The law of independently assigned sorted numerical timestamps after applying a measurable clock map. -/
noncomputable def discreteMappedSortedClockLaw (n : ℕ) (f : ℝ → ℝ) (_hf : Measurable f) : Measure (Fin n → ℝ) :=
  (Instance.sortedTimesLaw n).map (fun s i => f (s i))

instance discreteMappedSortedClockLaw_probability (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    IsProbabilityMeasure (discreteMappedSortedClockLaw n f hf) :=
  Measure.isProbabilityMeasure_map (measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i))).aemeasurable

noncomputable def roundedPreparedDiscreteRankPolicy (νP : Measure PSeed) [IsProbabilityMeasure νP]
    (times : Measure (Fin n → ℝ)) [IsProbabilityMeasure times]
    (zlo zhi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (a : DiscretePreparation n m J) : RandomizedRankPolicy n where
  Seed := (Fin n → ℝ) × PolicyQueryArray n J PSeed
  seedLaw := times.prod (policyQueryArrayLaw νP)
  rule := (preparedDiscretePolicy zlo zhi estimate a).clockToRank
  measurable_rule := (preparedDiscretePolicy zlo zhi estimate a).clockToRank_measurable
    (preparedDiscretePolicy_isMeasurable zlo zhi estimate he a)

noncomputable def roundedDiscreteComparisonPolicy (νP : Measure PSeed) [IsProbabilityMeasure νP]
    {f : ℝ → ℝ} (hf : Measurable f) (zlo zhi : ℝ)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (a : DiscretePreparation n m J) : RandomizedPolicy n :=
  RandomizedPolicy.ofRule (policyQueryArrayLaw (n := n) (J := J) νP)
    (preparedDiscretePolicy zlo zhi (discreteClockEstimate f estimate) a)
    (preparedDiscretePolicy_isMeasurable zlo zhi (discreteClockEstimate f estimate)
      (measurable_discreteClockEstimate hf estimate he) a)

omit [MeasurableSpace PSeed] in
lemma preparedDiscretePolicy_clockRounded_action {lo hi : ℝ} (hlo : 0≤lo)
    (hlh : lo≤hi) (hhi : hi≤1/4) (f : ℝ→ℝ)
    (hf : ∀ t∈Icc (0:ℝ) 1,f t∈Icc (0:ℝ) t)
    (estimate : ContinuationEstimator n m PSeed) (a : DiscretePreparation n m J)
    (r : PolicyQueryArray n J PSeed) (s : Fin n→ℝ) (hs : StrictMono s)
    (hU : ∀ k,s k∈Icc (0:ℝ) 1) (p : Equiv.Perm (Fin n)) (x : Fin n→ℝ) (i : Fin n) :
    (preparedDiscretePolicy lo hi (discreteClockEstimate f estimate) a).action r Finset.univ x
        (Instance.reconstructClocks (s,p)) i=
      (preparedDiscretePolicy lo hi estimate a).clockToRank.action (f ∘ s,r) p x i := by
  let π := preparedDiscretePolicy lo hi estimate a
  have hA : (preparedDiscretePolicy lo hi (discreteClockEstimate f estimate) a).action r Finset.univ x
      (Instance.reconstructClocks (s,p)) i=
      (π.withClockAnnotations f).action r Finset.univ x (Instance.reconstructClocks (s,p)) i := by
    exact discreteFamilyPolicy_clockRounded hlo hlh hhi f estimate a.2 (a.1,r)
      (hU (p.symm i)) (hf _ (hU (p.symm i))) i (x i) _
  exact hA.trans (π.withClockAnnotations_action f r s hs p x i)

section

variable (P : Instance n) (νP : Measure PSeed) [IsProbabilityMeasure νP]
  {f : ℝ → ℝ} (hf : Measurable f) {zlo zhi : ℝ} (h0 : 0≤zlo) (hz : zlo≤zhi) (hhi : zhi≤1/4)
  (hF : ∀ t∈Icc (0 : ℝ) 1, f t∈Icc (0 : ℝ) t)
  (estimate : ContinuationEstimator n m PSeed)
  (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  (a : DiscretePreparation n m J)

local notation "N" => policyQueryArrayLaw (n := n) (J := J) νP
local notation "A" => roundedDiscreteComparisonPolicy (J := J) νP hf zlo zhi estimate he a
local notation "S" => Instance.sortedTimesLaw n

include hf in
private lemma measurable_round_sorted : Measurable (fun s : Fin n → ℝ => fun i => f (s i)) :=
  measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i))

local notation "R" =>
  roundedPreparedDiscreteRankPolicy (J := J) νP (discreteMappedSortedClockLaw n f hf) zlo zhi estimate he a

private def roundRankDeployment (ω : (A).clockToRank.World) : (R).World :=
  (ω.1,ω.2.1,f ∘ ω.2.2.1,ω.2.2.2)

private lemma roundRankDeployment_measurePreserving :
    MeasurePreserving (roundRankDeployment νP hf estimate he a) ((A).clockToRank.worldLaw P) ((R).worldLaw P) := by
  have hM : MeasurePreserving (fun s : Fin n → ℝ => fun i => f (s i)) S (discreteMappedSortedClockLaw n f hf) :=
    ⟨measurable_round_sorted hf,rfl⟩
  exact (MeasurePreserving.id P.valuesLaw).prod ((MeasurePreserving.id (Instance.uniformPermutationLaw n)).prod
    (hM.prod (MeasurePreserving.id N)))

private lemma roundRankDeployment_ae_clock_unit :
    ∀ᵐ ω : (A).clockToRank.World ∂(A).clockToRank.worldLaw P,
      StrictMono ω.2.2.1 ∧ ∀ i, ω.2.2.1 i∈Icc (0 : ℝ) 1 := by
  have hM := (A).clockToRankWorld_measurePreserving P
  filter_upwards [(A).clockToRank_sortedTimes_regular P,
    hM.quasiMeasurePreserving.ae (P.world_clocks_mem_unitInterval N)] with ω hS hU
  refine ⟨hS.1,fun i => ?_⟩
  have h := hU (ω.2.1 i)
  simpa only [RandomizedPolicy.clockToRankWorld,Instance.reconstructClocks,Equiv.symm_apply_apply] using h

include h0 hz hhi hF in
theorem roundedPreparedDiscreteRankPolicy_expectedReward_eq (hP : Integrable Instance.maximum P.valuesLaw) :
    (R).expectedReward P=(A).expectedReward P := by
  let L := (A).clockToRank.worldLaw P
  let U := (A).clockToRankWorld
  let V := roundRankDeployment (J := J) νP hf (zlo := zlo) (zhi := zhi) estimate he a
  have h1 := (A).clockToRankWorld_measurePreserving P
  have h2 := roundRankDeployment_measurePreserving (J := J) P νP hf (zlo := zlo) (zhi := zhi) estimate he a
  have hEq : ∀ᵐ ω ∂L, (R).realizedReward (V ω)=(A).realizedReward (U ω) := by
    filter_upwards [roundRankDeployment_ae_clock_unit (J := J) P νP hf (zlo := zlo) (zhi := zhi) estimate he a] with ω hω
    let π := preparedDiscretePolicy (J := J) zlo zhi estimate a
    let s := ω.2.2.1
    let p := ω.2.1
    let r := ω.2.2.2
    let u := Instance.reconstructClocks (s,p)
    have h := Policy.outcomes_eq_of_actions_eq (A).rule π.clockToRank.rankToClock r (f ∘ s,r)
      Finset.univ ω.1 u (fun i =>
        (preparedDiscretePolicy_clockRounded_action h0 hz hhi f hF estimate a r s hω.1 hω.2 p ω.1 i).trans
          (π.clockToRank.rankToClock_action (f ∘ s,r) s hω.1 p ω.1 i).symm)
    exact (π.clockToRank.rankToClock_reward (f ∘ s,r) s hω.1 (fun k => (hω.2 k).2) p ω.1).symm.trans h.1.symm
  calc
    _ = ∫ ω,(R).realizedReward (V ω) ∂L :=
      (h2.hasLaw.integral_comp ((R).integrable_realizedReward P hP).aestronglyMeasurable).symm
    _ = ∫ ω,(A).realizedReward (U ω) ∂L := integral_congr_ae hEq
    _ = _ := h1.hasLaw.integral_comp ((A).integrable_realizedReward P hP).aestronglyMeasurable

include h0 hz hhi hF in
theorem roundedPreparedDiscreteRankPolicy_reachProbability_eq (i : Fin n) :
    (R).reachProbability P i=(A).rule.reachProbability P N i := by
  let L := (A).clockToRank.worldLaw P
  let U := (A).clockToRankWorld
  let V := roundRankDeployment (J := J) νP hf (zlo := zlo) (zhi := zhi) estimate he a
  let E := {ω : (R).World | (R).rule.Reaches ω.2.2 ω.2.1 ω.1 i}
  let F := {ω : (A).World | (A).rule.Reaches ω.2.2 ω.1 ω.2.1 i}
  have hE : MeasurableSet E := (R).rule.measurableSet_reaches (R).measurable_rule
    (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
    (fun j => (measurable_pi_apply j).comp measurable_fst) i
  have hF' : MeasurableSet F := (A).rule.measurableSet_reaches (A).measurable_rule
    (measurable_snd.comp measurable_snd) (fun j => (measurable_pi_apply j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) i
  have h1 := (A).clockToRankWorld_measurePreserving P
  have h2 := roundRankDeployment_measurePreserving (J := J) P νP hf (zlo := zlo) (zhi := zhi) estimate he a
  have hEq : V ⁻¹' E =ᵐ[L] U ⁻¹' F := by
    filter_upwards [roundRankDeployment_ae_clock_unit (J := J) P νP hf (zlo := zlo) (zhi := zhi) estimate he a] with ω hω
    apply propext
    let π := preparedDiscretePolicy (J := J) zlo zhi estimate a
    let s := ω.2.2.1
    let p := ω.2.1
    let r := ω.2.2.2
    let u := Instance.reconstructClocks (s,p)
    have h := Policy.outcomes_eq_of_actions_eq (A).rule π.clockToRank.rankToClock r (f ∘ s,r)
      Finset.univ ω.1 u (fun k =>
        (preparedDiscretePolicy_clockRounded_action h0 hz hhi f hF estimate a r s hω.1 hω.2 p ω.1 k).trans
          (π.clockToRank.rankToClock_action (f ∘ s,r) s hω.1 p ω.1 k).symm)
    change π.clockToRank.Reaches (f ∘ s,r) p ω.1 i ↔ (A).rule.Reaches r ω.1 u i
    have hR := π.clockToRank.rankToClock_reaches (f ∘ s,r) s hω.1 (fun k => (hω.2 k).2) p ω.1 i
    rw [← hR,Policy.Reaches,Policy.Reaches,h.2]
  change ((R).worldLaw P).real E=(P.worldLaw N).real F
  calc
    _ = L.real (V ⁻¹' E) := (congrArg ENNReal.toReal (h2.measure_preimage hE.nullMeasurableSet)).symm
    _ = L.real (U ⁻¹' F) := congrArg ENNReal.toReal (measure_congr hEq)
    _ = _ := congrArg ENNReal.toReal (h1.measure_preimage hF'.nullMeasurableSet)

end

end ProphetSecretary.Statistics.Calibration
