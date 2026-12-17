import ProphetSecretary.Statistics.Implementation.RealSharedPilotRuntime
import ProphetSecretary.Statistics.SharedPilotFiniteBitUpper

/-! # The real-arithmetic runtime and the global statistical guarantee

The joint oracle experiment uses independent real training arrays, independent
online offers, uniform arrival order and the literal product of finite fair
words. Its reward is the first accepted offer, or zero when none is accepted.
-/
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration.RealSharedPilotRuntime
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

noncomputable def learner (x : DiscreteExecutionParameters) : RankLearner x.n (SharedPilot.sampleBudget x.m) :=
  SharedPilot.fairMarkRankLearner (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)
    (SharedPilot.fairMarkBits x.n x.m)

lemma decision_learner (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m))
    (bits : Bits x) (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    (decision x (prepare x y bits) k i offer H).1=(learner x).policy.decide
      (y,(bits.1,interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2)) k i offer H := by
  have h := SharedPilot.markedRankLearner_policy_decide
    (Measure.pi (fun _ : Fin (SharedPilot.markSlots x.n x.m) => fairBitVectorLaw (SharedPilot.fairMarkBits x.n x.m)))
    (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)
    (SharedPilot.fairMarkDecoder (SharedPilot.fairMarkBits x.n x.m)) (measurable_of_countable _)
    (y,(bits.1,interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2)) k i offer H
  exact (decision_markedRankPolicy x y bits k i offer H).trans h.symm

lemma learner_expectedReward (x : DiscreteExecutionParameters) (I : Instance x.n) :
    (learner x).expectedReward I=(SharedPilot.threeBlockFiniteBitLearner x.n x.m).expectedReward I := by
  rw [learner,SharedPilot.fairMarkRankLearner_expectedReward]
  have hL := executionRankLearner_rankToClock_eq (innerParameters x)
  change (SharedPilot.fairMarkLearner _ (executionRankLearner (innerParameters x)).rankToClock _).expectedReward I=_
  rw [hL]
  unfold SharedPilot.threeBlockFiniteBitLearner SharedPilot.publicFairMarkLearner
  rw [dif_pos (show 1≤x.m by have :=x.two_le; omega)]
  rfl

/-- The hard per-distribution budget holds for every training outcome. -/
lemma learner_hardBudget (x : DiscreteExecutionParameters) (y : Reservoir x.n (SharedPilot.sampleBudget x.m))
    (s : (learner x).Seed) (i : Fin x.n) :
    requests (trainingTranscript (learner x).request s y) i≤3*x.m := by
  simpa only [SharedPilot.sampleBudget_eq] using (learner x).hard_budget s y i

noncomputable def bitsLaw (x : DiscreteExecutionParameters) : Measure (Bits x) :=
  (Measure.pi (fun _ : Fin (SharedPilot.markSlots x.n x.m) => fairBitVectorLaw (SharedPilot.fairMarkBits x.n x.m))).prod
    (discreteCalibrationBitsLaw ((innerParameters x).targetSchedule.keyLaw x.n)
      ((innerParameters x).policySchedule.keyLaw x.n) (innerParameters x).clockBits)

instance (x : DiscreteExecutionParameters) : IsProbabilityMeasure (bitsLaw x) := by
  unfold bitsLaw
  infer_instance

abbrev OracleWorld (x : DiscreteExecutionParameters) :=
  (Fin x.n → ℝ) × (Equiv.Perm (Fin x.n) × (Reservoir x.n (SharedPilot.sampleBudget x.m) × Bits x))

noncomputable def oracleWorldLaw (x : DiscreteExecutionParameters) (I : Instance x.n) : Measure (OracleWorld x) :=
  I.valuesLaw.prod ((Instance.uniformPermutationLaw x.n).prod ((I.reservoirLaw (SharedPilot.sampleBudget x.m)).prod (bitsLaw x)))

noncomputable def worldMap (x : DiscreteExecutionParameters) :
    OracleWorld x → ((Fin x.n → ℝ) × (Equiv.Perm (Fin x.n) ×
      (Reservoir x.n (SharedPilot.sampleBudget x.m) × (learner x).Seed))) :=
  Prod.map id (Prod.map id (Prod.map id (Prod.map id (interpretDiscreteCalibrationBits (innerParameters x).clockBits))))

/-- Exact correspondence of the complete real-oracle experiment and the
statistical learner's input law, without an encoding hypothesis. -/
theorem oracleWorld_measurePreserving (x : DiscreteExecutionParameters) (I : Instance x.n) :
    MeasurePreserving (worldMap x) (oracleWorldLaw x I) (((learner x).randomizedPolicy I).worldLaw I) := by
  have hBits := interpretDiscreteCalibrationBits_measurePreserving (n:=x.n) (m:=x.m) (J:=(innerParameters x).grid)
    ((innerParameters x).targetSchedule.keyLaw x.n) ((innerParameters x).policySchedule.keyLaw x.n)
    (innerParameters x).clockBits
  exact (MeasurePreserving.id I.valuesLaw).prod ((MeasurePreserving.id (Instance.uniformPermutationLaw x.n)).prod
    ((MeasurePreserving.id (I.reservoirLaw (SharedPilot.sampleBudget x.m))).prod ((MeasurePreserving.id _).prod hBits)))

instance (x : DiscreteExecutionParameters) (I : Instance x.n) : IsProbabilityMeasure (oracleWorldLaw x I) := by
  unfold oracleWorldLaw
  infer_instance

noncomputable def oracleAction (x : DiscreteExecutionParameters) (w : OracleWorld x) (i : Fin x.n) : Bool :=
  (decision x (prepare x w.2.2.1 w.2.2.2) (w.2.1.symm i) i (w.1 i) (rankHistory w.2.1 w.1 (w.2.1.symm i))).1

lemma oracleAction_eq (x : DiscreteExecutionParameters) (w : OracleWorld x) (i : Fin x.n) :
    oracleAction x w i=(learner x).policy.action (worldMap x w).2.2 (worldMap x w).2.1 (worldMap x w).1 i := by
  rcases w with ⟨values,order,rows,bits⟩
  exact decision_learner x rows bits (order.symm i) i (values i) (rankHistory order values (order.symm i))

noncomputable def oracleAccepted (x : DiscreteExecutionParameters) (w : OracleWorld x) : Finset (Fin x.n) :=
  Finset.univ.filter (fun i => oracleAction x w i=true)

lemma oracleAccepted_eq (x : DiscreteExecutionParameters) (w : OracleWorld x) :
    oracleAccepted x w=(learner x).policy.accepted (worldMap x w).2.2 (worldMap x w).2.1 (worldMap x w).1 := by
  ext i
  simp only [oracleAccepted,Finset.mem_filter,Finset.mem_univ,true_and,RankPolicy.mem_accepted,oracleAction_eq]

noncomputable def oracleReward (x : DiscreteExecutionParameters) (w : OracleWorld x) : ℝ :=
  ∑ i : Fin x.n,@ite ℝ
    (i∈oracleAccepted x w ∧ ∀ j∈oracleAccepted x w,w.2.1.symm i≤w.2.1.symm j)
    (Classical.propDecidable _) (w.1 i) 0

lemma oracleReward_eq (x : DiscreteExecutionParameters) (w : OracleWorld x) :
    oracleReward x w=(learner x).policy.reward (worldMap x w).2.2 (worldMap x w).2.1 (worldMap x w).1 := by
  rcases w with ⟨values,order,rows,bits⟩
  unfold oracleReward RankPolicy.reward RankPolicy.Selects RankPolicy.Reaches
  rw [oracleAccepted_eq]
  rfl

/-- Expected guarantees average training, independent fair words and online
randomness under exactly the actual oracle input law. -/
theorem oracleReward_integral (x : DiscreteExecutionParameters) (I : Instance x.n) :
    (∫ w,oracleReward x w ∂oracleWorldLaw x I)=(learner x).expectedReward I := by
  have h := oracleWorld_measurePreserving x I
  have hLaw := h.hasLaw.integral_comp ((learner x).randomizedPolicy I).measurable_realizedReward.aestronglyMeasurable
  simp_rw [oracleReward_eq]
  exact hLaw

/-- The actual real-arithmetic program attains the global sharp sample
rate uniformly over all finite independent nonnegative instances. -/
theorem oracle_reward_rate : ∃ D : ℝ,0<D ∧ ∃ m₀ : ℕ,2≤m₀ ∧ ∀ (x : DiscreteExecutionParameters),m₀≤x.m →
    ∀ I : Instance x.n,Integrable Instance.maximum I.valuesLaw →
      (optimalCompetitiveRatio-D/(x.m:ℝ))*I.expectedMaximum≤∫ w,oracleReward x w ∂oracleWorldLaw x I := by
  obtain ⟨D,hD,m₀,hm₀,h⟩ := SharedPilot.exists_threeBlockFiniteBitLearner_rate
  refine ⟨D,hD,m₀,hm₀,?_⟩
  intro x hm I hI
  rw [oracleReward_integral x I,learner_expectedReward]
  exact h x.n x.m x.positive_n hm I hI

end ProphetSecretary.Statistics.Calibration.RealSharedPilotRuntime
