import ProphetSecretary.Statistics.ClippedEmpiricalLearner
import ProphetSecretary.Statistics.DiscretePolicyFamily
import ProphetSecretary.Statistics.CalibratedInputProbability

/-!
# Selected empirical regret with the actual count cutoff

The comparison policy uses the empirical-or-zero first block and always
accepts the cap. On the count event it is the unguarded clipped empirical
policy. Outside it, the scalar regret is at most one. The actual count
cutoff probability therefore adds at most `1/m` to selected regret.
-/

set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m : ℕ} [NeZero m] {Seed : Type} [MeasurableSpace Seed]

noncomputable def calibratedExactPolicy (Z : Reservoir n m × Seed → ℝ) : Policy (Reservoir n m × Seed) n :=
  cappedHistoryThresholdPolicy (fun p t i H => empiricalValueThreshold (calibratedReservoir p.1) 1 (Z p) (unseen H) t i)

lemma calibratedExactPolicy_isMeasurable {Z : Reservoir n m × Seed → ℝ} (hZ : Measurable Z) :
    (calibratedExactPolicy Z).IsMeasurable := by
  apply cappedHistoryThresholdPolicy_isMeasurable
  let Ω := (Reservoir n m × Seed) × (ℝ × (Fin n × (ℝ × History n)))
  have hy (i : Fin n) (j : Fin m) : Measurable (fun p : Ω => calibratedReservoir p.1.1 i j) :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_calibratedReservoir)).comp (measurable_fst.comp measurable_fst)
  have ht : Measurable (fun p : Ω => p.2.1) := by fun_prop
  have hi : Measurable (fun p : Ω => p.2.2.1) := by fun_prop
  have hA : Measurable (fun p : Ω => unseen p.2.2.2.2) := measurable_unseen.comp (by fun_prop)
  exact measurable_empiricalValueThreshold hy measurable_const (hZ.comp measurable_fst) ht hA hi

noncomputable def calibratedExactLearner (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : Reservoir n m × Seed → ℝ) (hZ : Measurable Z) : Learner n m :=
  Learner.ofSamplePolicy Seed ν (calibratedExactPolicy Z) (calibratedExactPolicy_isMeasurable hZ)

lemma calibratedExactLearner_frozenRule (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : Reservoir n m × Seed → ℝ) (hZ : Measurable Z) (y : Reservoir n m) (r : Seed)
    (hz : 0≤Z (y,r)) :
    (calibratedExactLearner ν Z hZ).frozenRule y r=
      canonicalCappedPolicy (totalEmpiricalInstance (calibratedReservoir y)) (Z (y,r)) := by
  have he : ((calibratedExactLearner ν Z hZ).frozenRule y r).decide=
      (canonicalCappedPolicy (totalEmpiricalInstance (calibratedReservoir y)) (Z (y,r)) : Policy Unit n).decide := by
    funext s t i x H
    cases s
    change (Learner.ofSamplePolicy Seed ν (calibratedExactPolicy Z) (calibratedExactPolicy_isMeasurable hZ)).policy.decide (y,r) t i x H=_
    rw [Learner.ofSamplePolicy_decide]
    change decide (x=1 ∨ (0<x ∧ empiricalValueThreshold (calibratedReservoir y) 1 (Z (y,r)) (unseen H) t i≤x))=_
    rw [empiricalValueThreshold_eq (calibratedReservoir y) (by norm_num : (0:ℝ)<1) hz]
    rfl
  exact congrArg Policy.mk he

lemma calibratedExactLearner_good_scalarObjective (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : Reservoir n m × Seed → ℝ) (hZ : Measurable Z) (y : Reservoir n m) (r : Seed)
    (hz : 0≤Z (y,r)) (hGood : empiricalPositiveCount (reservoirCoordinates y)≤calibratedCountCutoff m)
    (P : Instance n) :
    ((calibratedExactLearner ν Z hZ).frozenRandomizedPolicy y r).scalarObjective P 1 (Z (y,r))=
      ((Learner.empiricalClipped ν Z hZ).frozenRandomizedPolicy y r).scalarObjective P 1 (Z (y,r)) := by
  have hY : calibratedReservoir y=y := if_pos hGood
  have hRule : (calibratedExactLearner ν Z hZ).frozenRule y r=(Learner.empiricalClipped ν Z hZ).frozenRule y r := by
    rw [calibratedExactLearner_frozenRule ν Z hZ y r hz,Learner.empiricalClipped_frozenRule ν Z hZ y r hz,hY]
  change (∫ ω : World n Unit,1*((calibratedExactLearner ν Z hZ).frozenRule y r).reward ω.2.2 Finset.univ ω.1 ω.2.1+
    Z (y,r)*((calibratedExactLearner ν Z hZ).frozenRule y r).stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()))=_
  simp_rw [hRule]
  rfl

/-- Actual selected-regret bound after empirical-or-zero preprocessing. -/
theorem calibratedExactLearner_expected_regret_le (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hM : P.expectedMaximum≤1/64)
    (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ))
    (ν : Measure Seed) [IsProbabilityMeasure ν] {Z : Reservoir n m × Seed → ℝ}
    (hZ : Measurable Z) {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4)
    (hRange : ∀ p,Z p∈Icc lo (1/4:ℝ)) :
    (∫ p,optimalScalarValue P 1 (Z p)-
      ((calibratedExactLearner ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)
      ∂(P.reservoirLaw m).prod ν)≤
      (empiricalCandidateRegretConstant lo (1/4)+1)*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hcap
  let μ := (P.reservoirLaw m).prod ν
  let B : Set (Reservoir n m × Seed) := {p | calibratedCountCutoff m<empiricalPositiveCount (reservoirCoordinates p.1)}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (measurable_empiricalPositiveCount.comp (reservoirCoordinates.measurable.comp measurable_fst))
  have hFlag : Integrable (fun p : Reservoir n m × Seed => if p∈B then (1:ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite hB measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun p => by split_ifs <;> norm_num))
  have hFlagMean : (∫ p : Reservoir n m × Seed,if p∈B then (1:ℝ) else 0 ∂μ)=μ.real B := by
    simpa only [Set.indicator_apply,Pi.one_apply] using integral_indicator_one (μ:=μ) hB
  have hp : MeasurePreserving (fun p : Reservoir n m × Seed => reservoirCoordinates p.1) μ (P.trainingCoordinateLaw m) :=
    (P.reservoirCoordinates_measurePreserving m).comp measurePreserving_fst
  have hCut : MeasurableSet {a : (Fin n × Fin m) → ℝ | calibratedCountCutoff m<empiricalPositiveCount a} :=
    measurableSet_lt measurable_const measurable_empiricalPositiveCount
  have hMap := congrArg ENNReal.toReal (hp.measure_preimage hCut.nullMeasurableSet)
  have hProb : μ.real B≤1/(m:ℝ) := hMap.trans_le (calibratedInput_cutoff_probability_le_inverse P hm hCount)
  have hL : Integrable (fun p : Reservoir n m × Seed => optimalScalarValue P 1 (Z p)-
      ((calibratedExactLearner ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)) μ :=
    (calibratedExactLearner ν Z hZ).integrable_selectedRegret P hP hZ
      (fun p => (hlo.trans_le (hRange p).1).le) (Filter.Eventually.of_forall (fun p => (hRange p).2))
  have hK : Integrable (fun p : Reservoir n m × Seed => optimalScalarValue P 1 (Z p)-
      ((Learner.empiricalClipped ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)) μ :=
    (Learner.empiricalClipped ν Z hZ).integrable_selectedRegret P hP hZ
      (fun p => (hlo.trans_le (hRange p).1).le) (Filter.Eventually.of_forall (fun p => (hRange p).2))
  have hPoint (p : Reservoir n m × Seed) : optimalScalarValue P 1 (Z p)-
      ((calibratedExactLearner ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)≤
      (optimalScalarValue P 1 (Z p)-((Learner.empiricalClipped ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p))+
      (if p∈B then 1 else 0) := by
    by_cases hBad : p∈B
    · rw [if_pos hBad]
      have hz0 := (hlo.trans_le (hRange p).1).le
      have hNonneg := ((calibratedExactLearner ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective_nonnegative P hP zero_le_one hz0
      have hOpt := scalarObjective_le_optimal ((Learner.empiricalClipped ν Z hZ).frozenRandomizedPolicy p.1 p.2) P hP zero_le_one hz0
      have hV := optimalScalarValue_le_benchmark P hP zero_le_one hz0
      simp only [one_mul] at hV
      linarith [(hRange p).2]
    · rw [if_neg hBad,add_zero]
      have hGood : empiricalPositiveCount (reservoirCoordinates p.1)≤calibratedCountCutoff m := le_of_not_gt hBad
      have he := calibratedExactLearner_good_scalarObjective ν Z hZ p.1 p.2 (hlo.le.trans (hRange p).1) hGood P
      simpa only [Prod.eta] using le_of_eq (congrArg (fun x : ℝ => optimalScalarValue P 1 (Z p)-x) he)
  have h := integral_mono hL (hK.add hFlag) hPoint
  simp only [Pi.add_apply] at h
  rw [integral_add hK hFlag,hFlagMean] at h
  have hRegret := Learner.empiricalClipped_expected_regret_le P hcap hM ν hZ hlo hlh hRange
  have hSum := h.trans (add_le_add hRegret hProb)
  have hS := P.totalFirstMoment_nonnegative
  have hC := (empiricalCandidateRegretConstant_positive hlo hlh).le
  apply hSum.trans
  have hNum : empiricalCandidateRegretConstant lo (1/4)*P.totalFirstMoment*(1+P.totalFirstMoment)+1≤
      (empiricalCandidateRegretConstant lo (1/4)+1)*(1+P.totalFirstMoment*(1+P.totalFirstMoment)) := by nlinarith
  have hScaled := div_le_div_of_nonneg_right hNum (Nat.cast_nonneg m)
  convert hScaled using 1
  ring

end ProphetSecretary.Statistics.Calibration
