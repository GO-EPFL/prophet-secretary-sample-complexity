import ProphetSecretary.Statistics.Implementation.DiscreteBitInputs
import ProphetSecretary.Statistics.DiscreteCalibratedLearner
import ProphetSecretary.Statistics.RankCalibratedLearner

/-! # The discrete learner with causal rank-ordered clock annotations -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n m J : ℕ} {TSeed PSeed : Type}

abbrev DiscreteRankProfile (n J : ℕ) (PSeed : Type) :=
  (Fin n → ℝ) × DiscreteRankValidationAux n J ℝ PSeed

noncomputable def discreteRankDuration (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (d : DiscreteRankProfile n J PSeed) (j : Fin (J+1)) : ℝ :=
  (discreteFamilyPolicy lo hi estimate j).clockToRank.reportedDuration
    (d.2.1.2,(q,d.2.2.1)) d.2.1.1 d.1 d.2.1.2

lemma measurable_discreteRankDuration [MeasurableSpace PSeed]
    {Ω : Type*} [MeasurableSpace Ω] (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {q : Ω → Reservoir n m} {d : Ω → DiscreteRankProfile n J PSeed}
    (hq : Measurable q) (hd : Measurable d) (j : Fin (J+1)) :
    Measurable (fun ω => discreteRankDuration lo hi estimate (q ω) (d ω) j) := by
  let π := discreteFamilyPolicy lo hi estimate j
  let s := fun ω => (d ω).2.1.2
  let r := fun ω => (s ω,(q ω,(d ω).2.2.1))
  let a := fun ω => (d ω).2.1.1
  let x := fun ω => (d ω).1
  have hs : Measurable s := (measurable_snd.comp (measurable_fst.comp measurable_snd)).comp hd
  have hr : Measurable r := hs.prodMk (hq.prodMk ((by fun_prop : Measurable (fun z : DiscreteRankProfile n J PSeed => z.2.2.1)).comp hd))
  have ha : Measurable a := (measurable_fst.comp (measurable_fst.comp measurable_snd)).comp hd
  have hx (i : Fin n) : Measurable (fun ω => x ω i) := (measurable_pi_apply i).comp (measurable_fst.comp hd)
  have hπ := π.clockToRank_measurable (discreteFamilyPolicy_isMeasurable lo hi estimate he j)
  change Measurable (fun ω => 1-∑ i : Fin n,if π.clockToRank.Selects (r ω) (a ω) (x ω) i
    then 1-s ω ((a ω).symm i) else 0)
  apply Measurable.const_sub
  apply Finset.measurable_sum
  intro i _
  have hI := (measurable_of_finite (fun p : Equiv.Perm (Fin n) => p.symm i)).comp ha
  have hV := measurable_rank_time_eval.comp (hs.prodMk hI)
  exact Measurable.ite (π.clockToRank.measurableSet_selects hπ hr ha hx i)
    (measurable_const.sub hV) measurable_const

noncomputable def prepareRankDiscreteCalibration [NeZero m] (lo hi : ℝ)
    (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
    (p : Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed) : DiscretePreparation n m J :=
  let data := trainingAndValidation p.1
  let q := reservoirCoordinates.symm data.1
  let rho := computedDiscreteTarget lo hi target q p.2.1
  let category := fun l => orderedDurationIndex
    (discreteRankDuration lo hi estimate q (data.2 l,p.2.2.1 l)) (p.2.2.1 l).2.2
  (q,discreteSelectedPolicyIndex category rho)

set_option maxHeartbeats 800000 in
lemma measurable_prepareRankDiscreteCalibration [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => target p.1 p.2.1 p.2.2))
    (hP : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Measurable (prepareRankDiscreteCalibration (J := J) lo hi target estimate) := by
  let Ω := Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed
  have hData := (trainingAndValidation_measurePreserving (m := m) (zeroInstance n)).measurable.comp
    (measurable_fst : Measurable (Prod.fst : Ω → Reservoir n (2*m)))
  have hq : Measurable (fun p : Ω => reservoirCoordinates.symm (trainingAndValidation p.1).1) :=
    reservoirCoordinates.symm.measurable.comp (measurable_fst.comp hData)
  have hRho := measurable_computedDiscreteTarget lo hi target hT hq (by fun_prop : Measurable (fun p : Ω => p.2.1))
  have hCat : Measurable (fun p : Ω => fun l => orderedDurationIndex
      (discreteRankDuration lo hi estimate (reservoirCoordinates.symm (trainingAndValidation p.1).1)
        ((trainingAndValidation p.1).2 l,p.2.2.1 l)) (p.2.2.1 l).2.2) := by
    apply measurable_pi_lambda
    intro l
    apply measurable_orderedDurationIndex
    · intro j
      have hProfile : Measurable (fun p : Ω => ((trainingAndValidation p.1).2 l,p.2.2.1 l)) :=
        ((measurable_pi_apply l).comp (measurable_snd.comp hData)).prodMk (by fun_prop)
      exact measurable_discreteRankDuration lo hi estimate hP hq hProfile j
    · fun_prop
  have hFinal := hq.prodMk (measurable_discreteSelectedPolicyIndex.comp (hCat.prodMk hRho))
  convert hFinal using 1
  funext p
  rfl

noncomputable def rankDiscreteSamplePolicy [NeZero m] (lo hi : ℝ)
    (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed) :
    RankPolicy (Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed) n where
  decide p k i x H :=
    let a := prepareRankDiscreteCalibration lo hi target estimate p
    (discreteFamilyPolicy lo hi estimate a.2).clockToRank.decide (p.2.2.2.1,(a.1,p.2.2.2.2)) k i x H

set_option maxHeartbeats 800000 in
lemma rankDiscreteSamplePolicy_isMeasurable [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => target p.1 p.2.1 p.2.2))
    (hP : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    (rankDiscreteSamplePolicy (J := J) lo hi target estimate).IsMeasurable := by
  let Ω := (Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed) × (Fin n × (Fin n × (ℝ × RankHistory n)))
  let A := ((Fin n → ℝ) × (Reservoir n m × PolicyQueryArray n J PSeed)) ×
    (Fin n × (Fin n × (ℝ × RankHistory n)))
  have hPrep := (measurable_prepareRankDiscreteCalibration lo hi target estimate hT hP).comp
    (measurable_fst : Measurable (Prod.fst : Ω → Reservoir n (2*m) × DiscreteRankInput n m J ℝ TSeed PSeed))
  have hPolicy : Measurable (fun p : A × Fin (J+1) =>
      (discreteFamilyPolicy lo hi estimate p.2).clockToRank.decide p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2) :=
    measurable_from_prod_countable_left (fun j => (discreteFamilyPolicy lo hi estimate j).clockToRank_measurable
      (discreteFamilyPolicy_isMeasurable lo hi estimate hP j))
  have hTime : Measurable (fun p : Ω => p.1.2.2.2.1) := by fun_prop
  have hQuery : Measurable (fun p : Ω => p.1.2.2.2.2) := by fun_prop
  have hInput : Measurable (fun p : Ω =>
      ((p.1.2.2.2.1,((prepareRankDiscreteCalibration lo hi target estimate p.1).1,p.1.2.2.2.2)),p.2)) :=
    (hTime.prodMk ((measurable_fst.comp hPrep).prodMk hQuery)).prodMk measurable_snd
  have hIndex := measurable_snd.comp hPrep
  have h := hPolicy.comp (hInput.prodMk hIndex)
  simpa only [RankPolicy.IsMeasurable,rankDiscreteSamplePolicy,Function.comp_def] using h

noncomputable def discreteRankLearnerCore [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]
    (lo hi : ℝ) (ν : Measure (DiscreteRankInput n m J ℝ TSeed PSeed)) [IsProbabilityMeasure ν]
    (target : DiscreteTargetEstimator n m TSeed) (estimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => target p.1 p.2.1 p.2.2))
    (hP : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) : RankLearner n (2*m) :=
  RankLearner.ofComputedSamplePolicy _ ν (rankDiscreteSamplePolicy lo hi target estimate)
    (rankDiscreteSamplePolicy_isMeasurable lo hi target estimate hT hP)

end ProphetSecretary.Statistics.Calibration
