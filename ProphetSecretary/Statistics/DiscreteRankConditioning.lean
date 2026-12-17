import ProphetSecretary.Statistics.DiscreteRankLearner
import ProphetSecretary.Statistics.DiscreteRoundedPolicyLaw
import ProphetSecretary.Probability.ProductRegrouping

/-! # Conditioning the rank learner on its prepared offline data -/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type}

abbrev DiscreteRankOffline (n m J : ℕ) (TSeed PSeed : Type) :=
  DiscreteFirstInformation n m J TSeed × (Fin m → DiscreteRankProfile n J PSeed)
abbrev DiscreteRankOnline (n J : ℕ) (PSeed : Type) :=
  (Fin n→ℝ) × PolicyQueryArray n J PSeed

noncomputable def discreteRankSeedLaw [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νV : Measure (DiscreteRankValidationAux n J ℝ PSeed))
    (times : Measure (Fin n→ℝ)) (νP : Measure PSeed) :
    Measure (DiscreteRankInput n m J ℝ TSeed PSeed) :=
  (Measure.pi (fun _ : Fin (J+1) => νT)).prod
    ((Measure.pi (fun _ : Fin m => νV)).prod (times.prod (policyQueryArrayLaw νP)))

instance [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νV : Measure (DiscreteRankValidationAux n J ℝ PSeed))
    (times : Measure (Fin n→ℝ)) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νV] [IsProbabilityMeasure times] [IsProbabilityMeasure νP] :
    IsProbabilityMeasure (discreteRankSeedLaw (m:=m) νT νV times νP) := by
  unfold discreteRankSeedLaw
  infer_instance

noncomputable def discreteRankOfflineLaw [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νV : Measure (DiscreteRankValidationAux n J ℝ PSeed)) :
    Measure (DiscreteRankOffline n m J TSeed PSeed) :=
  ((P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => νT))).prod
    (Measure.pi (fun _ : Fin m => P.valuesLaw.prod νV))

instance [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νV : Measure (DiscreteRankValidationAux n J ℝ PSeed))
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νV] :
    IsProbabilityMeasure (discreteRankOfflineLaw (m:=m) P νT νV) := by
  unfold discreteRankOfflineLaw
  infer_instance

def discreteRankExperiment (p : Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed) :
    DiscreteRankOffline n m J TSeed PSeed × DiscreteRankOnline n J PSeed :=
  let a := trainingAndValidation p.1
  (((a.1,p.2.1),fun l => (a.2 l,p.2.2.1 l)),p.2.2.2)

lemma discreteRankExperiment_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νV : Measure (DiscreteRankValidationAux n J ℝ PSeed))
    (times : Measure (Fin n→ℝ)) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νV] [IsProbabilityMeasure times] [IsProbabilityMeasure νP] :
    MeasurePreserving (discreteRankExperiment (n:=n) (m:=m) (J:=J))
      ((P.reservoirLaw (2*m)).prod (discreteRankSeedLaw νT νV times νP))
      ((discreteRankOfflineLaw P νT νV).prod (times.prod (policyQueryArrayLaw νP))) := by
  let A := P.trainingCoordinateLaw m
  let B := Measure.pi (fun _ : Fin m => P.valuesLaw)
  let C := Measure.pi (fun _ : Fin (J+1) => νT)
  let D := Measure.pi (fun _ : Fin m => νV)
  let E := times.prod (policyQueryArrayLaw (n:=n) (J:=J) νP)
  have hData := (trainingAndValidation_measurePreserving (m:=m) P).prod
    (MeasurePreserving.id (discreteRankSeedLaw (n:=n) (m:=m) νT νV times νP))
  have hShuffle := productPairShuffle_measurePreserving A B C (D.prod E)
  have hAssoc := (MeasurePreserving.id (A.prod C)).prod
    ((measurePreserving_prodAssoc B D E).symm MeasurableEquiv.prodAssoc)
  have hZip := (measurePreserving_arrowProdEquivProdArrow (Fin n→ℝ)
    (DiscreteRankValidationAux n J ℝ PSeed) (Fin m)
    (fun _ => P.valuesLaw) (fun _ => νV)).symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have hJoin := (MeasurePreserving.id (A.prod C)).prod (hZip.prod (MeasurePreserving.id E))
  have hFinal := (measurePreserving_prodAssoc (A.prod C)
    (Measure.pi (fun _ : Fin m => P.valuesLaw.prod νV)) E).symm MeasurableEquiv.prodAssoc
  exact hFinal.comp (hJoin.comp (hAssoc.comp (hShuffle.comp hData)))

noncomputable def discreteRankOfflinePrepare [NeZero m] (lo hi : ℝ)
    (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
    (d : DiscreteRankOffline n m J TSeed PSeed) : DiscretePreparation n m J :=
  let q := reservoirCoordinates.symm d.1.1
  (q,discreteSelectedPolicyIndex (fun l => orderedDurationIndex
    (discreteRankDuration lo hi estimate q (d.2 l)) (d.2 l).2.2.2)
      (computedDiscreteTarget lo hi target q d.1.2))

lemma discreteRankOfflinePrepare_eq [NeZero m] (lo hi : ℝ)
    (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
    (p : Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed) :
    discreteRankOfflinePrepare lo hi target estimate (discreteRankExperiment p).1=
      prepareRankDiscreteCalibration lo hi target estimate p := rfl

lemma measurable_discreteRankOfflinePrepare [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => target p.1 p.2.1 p.2.2))
    (hP : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Measurable (discreteRankOfflinePrepare (J:=J) lo hi target estimate) := by
  let Ω := DiscreteRankOffline n m J TSeed PSeed
  have hq : Measurable (fun d : Ω => reservoirCoordinates.symm d.1.1) :=
    reservoirCoordinates.symm.measurable.comp (measurable_fst.comp measurable_fst)
  have hRho := measurable_computedDiscreteTarget lo hi target hT hq (by fun_prop : Measurable (fun d : Ω => d.1.2))
  have hCat : Measurable (fun d : Ω => fun l => orderedDurationIndex
      (discreteRankDuration lo hi estimate (reservoirCoordinates.symm d.1.1) (d.2 l)) (d.2 l).2.2.2) := by
    apply measurable_pi_lambda
    intro l
    have hd : Measurable (fun d : Ω => d.2 l) := (measurable_pi_apply l).comp measurable_snd
    exact measurable_orderedDurationIndex
      (fun j => measurable_discreteRankDuration lo hi estimate hP hq hd j)
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hd)))
  have h := hq.prodMk (measurable_discreteSelectedPolicyIndex.comp (hCat.prodMk hRho))
  convert h using 1
  funext d
  rfl

section
variable [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
variable (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
  (νV : Measure (DiscreteRankValidationAux n J ℝ PSeed)) (times : Measure (Fin n→ℝ))
  [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] [IsProbabilityMeasure νV] [IsProbabilityMeasure times]
  (lo hi : ℝ) (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => target p.1 p.2.1 p.2.2))
  (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
local notation "D" => DiscreteRankOffline n m J TSeed PSeed
local notation "S" => DiscreteRankOnline n J PSeed
local notation "O" => discreteRankOfflineLaw (m:=m) P νT νV
local notation "N" => times.prod (policyQueryArrayLaw (n:=n) (J:=J) νP)
local notation "A" => discreteRankOfflinePrepare (J:=J) lo hi target estimate
local notation "L" => discreteRankLearnerCore lo hi (discreteRankSeedLaw νT νV times νP) target estimate hT hC
local notation "C" => fun d : D => roundedPreparedDiscreteRankPolicy νP times lo hi estimate hC (A d)

private noncomputable def discretePreparedRankJointRule : RankPolicy (D×S) n where
  decide p k i x H := (preparedDiscretePolicy lo hi estimate (A p.1)).clockToRank.decide p.2 k i x H

include hT hC in
private lemma discretePreparedRankJointRule_isMeasurable :
    (discretePreparedRankJointRule (J:=J) lo hi target estimate).IsMeasurable := by
  let Ω := (D×S) × (Fin n × (Fin n × (ℝ × RankHistory n)))
  let E := ((Fin n→ℝ) × (Reservoir n m × PolicyQueryArray n J PSeed)) ×
    (Fin n × (Fin n × (ℝ × RankHistory n)))
  have hA : Measurable (fun p : Ω => A p.1.1) :=
    (measurable_discreteRankOfflinePrepare lo hi target estimate hT hC).comp (measurable_fst.comp measurable_fst)
  have hR : Measurable (fun p : Ω => p.1.2) := by fun_prop
  have hEval : Measurable (fun z : E × Fin (J+1) =>
      (discreteFamilyPolicy lo hi estimate z.2).clockToRank.decide z.1.1
        z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2) :=
    measurable_from_prod_countable_left (fun j => (discreteFamilyPolicy lo hi estimate j).clockToRank_measurable
      (discreteFamilyPolicy_isMeasurable lo hi estimate hC j))
  have hInput : Measurable (fun p : Ω => (((p.1.2.1,((A p.1.1).1,p.1.2.2)),p.2),(A p.1.1).2)) :=
    (((measurable_fst.comp hR).prodMk ((measurable_fst.comp hA).prodMk (measurable_snd.comp hR))).prodMk
      measurable_snd).prodMk (measurable_snd.comp hA)
  exact hEval.comp hInput

private noncomputable def discretePreparedRankJointPolicy : RandomizedRankPolicy n where
  Seed := D×S
  seedLaw := (O).prod N
  rule := discretePreparedRankJointRule lo hi target estimate
  measurable_rule := discretePreparedRankJointRule_isMeasurable lo hi target estimate hT hC
local notation "Q" => discretePreparedRankJointPolicy P νT νP νV times lo hi target estimate hT hC
private def discreteJointRankWorld (p : D × ((Fin n → ℝ) × (Equiv.Perm (Fin n) × S))) :
    (Fin n → ℝ) × (Equiv.Perm (Fin n) × (D × S)) :=
  (p.2.1,p.2.2.1,p.1,p.2.2.2)

omit [NeZero m] in
private lemma discreteJointRankWorld_measurePreserving :
    MeasurePreserving (discreteJointRankWorld (n := n) (m := m) (J := J) (TSeed := TSeed) (PSeed := PSeed))
      ((O).prod (P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod N)))
      (P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod ((O).prod N))) := by
  let X := P.valuesLaw
  let U := Instance.uniformPermutationLaw n
  have h1 := (MeasurePreserving.id O).prod ((measurePreserving_prodAssoc X U N).symm MeasurableEquiv.prodAssoc)
  have h2 := (measurePreserving_prodAssoc O (X.prod U) N).symm MeasurableEquiv.prodAssoc
  have h3 := (Measure.measurePreserving_swap (μ := O) (ν := X.prod U)).prod (MeasurePreserving.id N)
  have h4 := measurePreserving_prodAssoc (X.prod U) O N
  have h5 := measurePreserving_prodAssoc X U ((O).prod N)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private def discreteRawRankWorld
    (ω : (Fin n → ℝ) × (Equiv.Perm (Fin n) × (Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed))) :
    D × ((Fin n → ℝ) × (Equiv.Perm (Fin n) × S)) :=
  ((discreteRankExperiment ω.2.2).1,ω.1,ω.2.1,(discreteRankExperiment ω.2.2).2)

omit [NeZero m] in
private lemma discreteRawRankWorld_measurePreserving :
    MeasurePreserving (discreteRawRankWorld (n := n) (m := m) (J := J) (TSeed := TSeed) (PSeed := PSeed))
      (P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod
        ((P.reservoirLaw (2*m)).prod (discreteRankSeedLaw νT νV times νP))))
      ((O).prod (P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod N))) := by
  let X := P.valuesLaw
  let U := Instance.uniformPermutationLaw n
  let T := (P.reservoirLaw (2*m)).prod (discreteRankSeedLaw (n := n) (m := m) (J := J) νT νV times νP)
  have h1 := (measurePreserving_prodAssoc X U T).symm MeasurableEquiv.prodAssoc
  have h2 := (MeasurePreserving.id (X.prod U)).prod (discreteRankExperiment_measurePreserving
    (m := m) (J := J) P νT νV times νP)
  have h3 := (measurePreserving_prodAssoc (X.prod U) O N).symm MeasurableEquiv.prodAssoc
  have h4 := (Measure.measurePreserving_swap (μ := X.prod U) (ν := O)).prod (MeasurePreserving.id N)
  have h5 := measurePreserving_prodAssoc O (X.prod U) N
  have h6 := (MeasurePreserving.id O).prod (measurePreserving_prodAssoc X U N)
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

private lemma discreteJointRank_action (d : D) (s : S) (p : Equiv.Perm (Fin n)) (x : Fin n→ℝ) (i : Fin n) :
    (Q).rule.action (d,s) p x i=(C d).rule.action s p x i := rfl

private lemma discreteRawRank_action
    (ω : (Fin n → ℝ) × (Equiv.Perm (Fin n) × (Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed)))
    (i : Fin n) :
    (L).policy.action ω.2.2 ω.2.1 ω.1 i=
      (Q).rule.action ((discreteRankExperiment ω.2.2).1,(discreteRankExperiment ω.2.2).2) ω.2.1 ω.1 i := by
  exact RankLearner.ofComputedSamplePolicy_decide _ _ _ _ ω.2.2.1 ω.2.2.2 _ i _ _

theorem discreteRankLearnerCore_reward_eq_integral (hP : Integrable Instance.maximum P.valuesLaw) :
    (L).expectedReward P=∫ d,(C d).expectedReward P ∂O := by
  have hM := discreteJointRankWorld_measurePreserving (m := m) (J := J) P νT νP νV times
  have hS := discreteRawRankWorld_measurePreserving (m := m) (J := J) P νT νP νV times
  have hI := hM.integrable_comp_of_integrable ((Q).integrable_realizedReward P hP)
  have hMap := hS.hasLaw.integral_comp hI.aestronglyMeasurable
  calc
    _ = ∫ ω, (Q).realizedReward (discreteJointRankWorld (discreteRawRankWorld ω))
        ∂((L).randomizedPolicy P).worldLaw P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω =>
        RankPolicy.reward_eq_of_actions_eq _ _ _ _ _ _
          (discreteRawRank_action P νT νP νV times lo hi target estimate hT hC ω)
    _ = ∫ p, ((Q).realizedReward ∘ discreteJointRankWorld) p
        ∂(O).prod (P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod N)) := hMap
    _ = (∫ d,∫ w, ((Q).realizedReward ∘ discreteJointRankWorld) (d,w)
        ∂P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod N) ∂O) := integral_prod _ hI
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun d => integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        RankPolicy.reward_eq_of_actions_eq _ _ _ _ _ _
          (discreteJointRank_action P νT νP νV times lo hi target estimate hT hC d ω.2.2 ω.2.1 ω.1))

private noncomputable def discreteRankReachValue (π : RandomizedRankPolicy n) (i : Fin n) (ω : π.World) : ℝ :=
  if π.rule.Reaches ω.2.2 ω.2.1 ω.1 i then 1 else 0

private lemma discreteRankReachValue_integrable (π : RandomizedRankPolicy n) (i : Fin n) :
    Integrable (discreteRankReachValue π i) (π.worldLaw P) := by
  have h := π.rule.measurableSet_reaches π.measurable_rule (measurable_snd.comp measurable_snd)
    (measurable_fst.comp measurable_snd) (fun j => (measurable_pi_apply j).comp measurable_fst) i
  exact (integrable_const (1 : ℝ)).indicator h

private lemma discreteRankReachValue_integral (π : RandomizedRankPolicy n) (i : Fin n) :
    (∫ w,discreteRankReachValue π i w ∂π.worldLaw P)=π.reachProbability P i :=
  integral_indicator_one (π.rule.measurableSet_reaches π.measurable_rule (measurable_snd.comp measurable_snd)
    (measurable_fst.comp measurable_snd) (fun j => (measurable_pi_apply j).comp measurable_fst) i)

theorem discreteRankLearnerCore_reach_eq_integral (i : Fin n) :
    (L).reachProbability P i=∫ d,(C d).reachProbability P i ∂O := by
  let f := discreteRankReachValue Q i
  have hM := discreteJointRankWorld_measurePreserving (m := m) (J := J) P νT νP νV times
  have hS := discreteRawRankWorld_measurePreserving (m := m) (J := J) P νT νP νV times
  have hI := hM.integrable_comp_of_integrable (discreteRankReachValue_integrable P Q i)
  have hMap := hS.hasLaw.integral_comp hI.aestronglyMeasurable
  calc
    _ = ∫ ω,discreteRankReachValue ((L).randomizedPolicy P) i ω ∂((L).randomizedPolicy P).worldLaw P :=
      (discreteRankReachValue_integral P ((L).randomizedPolicy P) i).symm
    _ = ∫ ω,f (discreteJointRankWorld (discreteRawRankWorld ω)) ∂((L).randomizedPolicy P).worldLaw P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        have he := RankPolicy.reaches_iff_of_actions_eq _ _ _ _ _ _
          (discreteRawRank_action P νT νP νV times lo hi target estimate hT hC ω) i
        change (if (L).policy.Reaches ω.2.2 ω.2.1 ω.1 i then (1 : ℝ) else 0) =
          (if (Q).rule.Reaches ((discreteRankExperiment ω.2.2).1,
            (discreteRankExperiment ω.2.2).2) ω.2.1 ω.1 i then (1 : ℝ) else 0)
        by_cases hi : (L).policy.Reaches ω.2.2 ω.2.1 ω.1 i
        · rw [if_pos hi,if_pos (he.mp hi)]
        · rw [if_neg hi,if_neg (fun hj => hi (he.mpr hj))]
    _ = ∫ w,(f ∘ discreteJointRankWorld) w ∂(O).prod (P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod N)) := hMap
    _ = (∫ d,∫ w,(f ∘ discreteJointRankWorld) (d,w)
        ∂P.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod N) ∂O) := integral_prod _ hI
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun d => (integral_congr_ae
        (Filter.Eventually.of_forall fun w => by
          have he := RankPolicy.reaches_iff_of_actions_eq _ _ _ _ _ _
            (discreteJointRank_action P νT νP νV times lo hi target estimate hT hC d w.2.2 w.2.1 w.1) i
          simp only [f,discreteRankReachValue,Function.comp_def,discreteJointRankWorld,he])).trans (discreteRankReachValue_integral P (C d) i)

include hT in
lemma integrable_discreteRankConditionalReward (hP : Integrable Instance.maximum P.valuesLaw) :
    Integrable (fun d => (C d).expectedReward P) O := by
  have hM := discreteJointRankWorld_measurePreserving (m := m) (J := J) P νT νP νV times
  have hI := (hM.integrable_comp_of_integrable ((Q).integrable_realizedReward P hP)).integral_prod_left
  apply hI.congr
  exact Filter.Eventually.of_forall fun d => integral_congr_ae (Filter.Eventually.of_forall fun w =>
    RankPolicy.reward_eq_of_actions_eq _ _ _ _ _ _
      (discreteJointRank_action P νT νP νV times lo hi target estimate hT hC d w.2.2 w.2.1 w.1))

include hT in
lemma integrable_discreteRankConditionalReach (i : Fin n) :
    Integrable (fun d => (C d).reachProbability P i) O := by
  have hM := discreteJointRankWorld_measurePreserving (m := m) (J := J) P νT νP νV times
  have hI := (hM.integrable_comp_of_integrable (discreteRankReachValue_integrable P Q i)).integral_prod_left
  apply hI.congr
  exact Filter.Eventually.of_forall fun d => (integral_congr_ae
    (Filter.Eventually.of_forall fun w => by
      have he := RankPolicy.reaches_iff_of_actions_eq _ _ _ _ _ _
        (discreteJointRank_action P νT νP νV times lo hi target estimate hT hC d w.2.2 w.2.1 w.1) i
      simp only [discreteRankReachValue,Function.comp_def,discreteJointRankWorld,he])).trans (discreteRankReachValue_integral P (C d) i)

/-- Conditioning may equivalently retain the complete training and auxiliary
input, since the fresh online law is integrated independently. -/
theorem discreteRankLearnerCore_reward_eq_training_integral
    (hP : Integrable Instance.maximum P.valuesLaw) :
    (L).expectedReward P=∫ p,
      (roundedPreparedDiscreteRankPolicy νP times lo hi estimate hC
        (prepareRankDiscreteCalibration lo hi target estimate p)).expectedReward P
      ∂(P.reservoirLaw (2*m)).prod (discreteRankSeedLaw νT νV times νP) := by
  have hM := (measurePreserving_fst (μ:=O) (ν:=N)).comp
    (discreteRankExperiment_measurePreserving (m:=m) P νT νV times νP)
  exact (discreteRankLearnerCore_reward_eq_integral P νT νP νV times lo hi target estimate hT hC hP).trans
    (hM.hasLaw.integral_comp (integrable_discreteRankConditionalReward P νT νP νV times
      lo hi target estimate hT hC hP).aestronglyMeasurable).symm

theorem discreteRankLearnerCore_reach_eq_training_integral (i : Fin n) :
    (L).reachProbability P i=∫ p,
      (roundedPreparedDiscreteRankPolicy νP times lo hi estimate hC
        (prepareRankDiscreteCalibration lo hi target estimate p)).reachProbability P i
      ∂(P.reservoirLaw (2*m)).prod (discreteRankSeedLaw νT νV times νP) := by
  have hM := (measurePreserving_fst (μ:=O) (ν:=N)).comp
    (discreteRankExperiment_measurePreserving (m:=m) P νT νV times νP)
  exact (discreteRankLearnerCore_reach_eq_integral P νT νP νV times lo hi target estimate hT hC i).trans
    (hM.hasLaw.integral_comp (integrable_discreteRankConditionalReach P νT νP νV times
      lo hi target estimate hT hC i).aestronglyMeasurable).symm

end
end ProphetSecretary.Statistics.Calibration
