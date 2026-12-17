import ProphetSecretary.Statistics.BinarySharedPilotCorrespondence
import ProphetSecretary.Statistics.SharedPilotFiniteBitUpper
import ProphetSecretary.Statistics.DiscreteRationalInputLaw

/-! # The binary runtime has the global shared-pilot guarantee -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 512
open MeasureTheory
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration.SharedPilotRuntime
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

noncomputable def learner (x : DiscreteExecutionParameters) : RankLearner x.n (SharedPilot.sampleBudget x.m) :=
  SharedPilot.fairMarkRankLearner (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)
    (SharedPilot.fairMarkBits x.n x.m)

lemma referenceInput_eq (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x) :
    referenceInput x y bits=((fun i j => ((y i j).value:ℝ)),SharedPilot.seedFromMarks (innerLearner x).rankToClock
      (SharedPilot.unpackMarks (SharedPilot.fairMarkDecoder (SharedPilot.fairMarkBits x.n x.m) bits.1))
      (interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2)) :=
  congrArg (fun marks => ((fun i j => ((y i j).value:ℝ)),SharedPilot.seedFromMarks (innerLearner x).rankToClock marks
    (interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2)))
    (SharedPilot.countedBinaryUnpackMarks_value (SharedPilot.fairMarkBits x.n x.m) bits.1)

/-- Every online binary decision agrees with the actual three-block
statistical rank learner, for every raw encoded input and prefix. -/
theorem decision_learner (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (SharedPilot.sampleBudget x.m) → BinaryRational) (bits : Bits x)
    (k i : Fin x.n) (offer : BinaryRational) (H : SharedPilot.ValueHistory x.n (Fin x.n) BinaryRational) :
    (decision x (prepare x y bits) k i offer H).1=(learner x).policy.decide
      ((fun i j => ((y i j).value:ℝ)),(bits.1,interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2))
      k i (offer.value:ℝ) (binaryRankHistoryReal H) := by
  have hBase := decision_rankPolicy x y bits k i offer H
  have hInput := congrArg (fun p => (SharedPilot.rankPolicy (show 1≤x.m by have :=x.two_le; omega)
    (innerLearner x)).decide p k i (offer.value:ℝ) (binaryRankHistoryReal H)) (referenceInput_eq x y bits)
  have hModel := SharedPilot.markedRankLearner_policy_decide
    (Measure.pi (fun _ : Fin (SharedPilot.markSlots x.n x.m) => fairBitVectorLaw (SharedPilot.fairMarkBits x.n x.m)))
    (show 1≤x.m by have :=x.two_le; omega) (innerLearner x)
    (SharedPilot.fairMarkDecoder (SharedPilot.fairMarkBits x.n x.m)) (measurable_of_countable _)
    ((fun i j => ((y i j).value:ℝ)),(bits.1,interpretDiscreteCalibrationBits (innerParameters x).clockBits bits.2))
    k i (offer.value:ℝ) (binaryRankHistoryReal H)
  exact hBase.trans (hInput.trans hModel.symm)

lemma learner_expectedReward (x : DiscreteExecutionParameters) (I : Instance x.n) :
    (learner x).expectedReward I=(SharedPilot.threeBlockFiniteBitLearner x.n x.m).expectedReward I := by
  rw [learner,SharedPilot.fairMarkRankLearner_expectedReward]
  have hL := executionRankLearner_rankToClock_eq (innerParameters x)
  change (SharedPilot.fairMarkLearner _ (executionRankLearner (innerParameters x)).rankToClock _).expectedReward I=_
  rw [hL]
  unfold SharedPilot.threeBlockFiniteBitLearner SharedPilot.publicFairMarkLearner
  rw [dif_pos (show 1≤x.m by have :=x.two_le; omega)]
  rfl

noncomputable def bitsLaw (x : DiscreteExecutionParameters) : Measure (Bits x) :=
  (Measure.pi (fun _ : Fin (SharedPilot.markSlots x.n x.m) => fairBitVectorLaw (SharedPilot.fairMarkBits x.n x.m))).prod
    (discreteCalibrationBitsLaw ((innerParameters x).targetSchedule.keyLaw x.n)
      ((innerParameters x).policySchedule.keyLaw x.n) (innerParameters x).clockBits)

instance (x : DiscreteExecutionParameters) : IsProbabilityMeasure (bitsLaw x) := by
  unfold bitsLaw
  infer_instance

abbrev OracleWorld (x : DiscreteExecutionParameters) :=
  (Fin x.n → ℚ) × (Equiv.Perm (Fin x.n) × ((Fin x.n → Fin (SharedPilot.sampleBudget x.m) → ℚ) × Bits x))

noncomputable def oracleWorldLaw (x : DiscreteExecutionParameters) (ν : Fin x.n → Measure ℚ) : Measure (OracleWorld x) :=
  (Measure.pi ν).prod ((Instance.uniformPermutationLaw x.n).prod
    ((rationalReservoirLaw ν (SharedPilot.sampleBudget x.m)).prod (bitsLaw x)))

noncomputable def worldMap (x : DiscreteExecutionParameters) :
    OracleWorld x → ((Fin x.n → ℝ) × (Equiv.Perm (Fin x.n) ×
      (Reservoir x.n (SharedPilot.sampleBudget x.m) × (learner x).Seed))) :=
  Prod.map (fun values i => (values i:ℝ)) (Prod.map id (Prod.map (fun rows i j => (rows i j:ℝ))
    (Prod.map id (interpretDiscreteCalibrationBits (innerParameters x).clockBits))))

/-- The complete rational-oracle and fair-word experiment has exactly
the input law of the statistical learner. -/
theorem oracleWorld_measurePreserving (x : DiscreteExecutionParameters) (I : Instance x.n)
    (ν : Fin x.n → Measure ℚ) [∀ i,IsProbabilityMeasure (ν i)]
    (hOracle : ∀ i,Measure.map (fun q : ℚ => (q:ℝ)) (ν i)=I.law i) :
    MeasurePreserving (worldMap x) (oracleWorldLaw x ν) (((learner x).randomizedPolicy I).worldLaw I) := by
  have hValues := rationalOracle_values_measurePreserving I ν hOracle
  have hTraining := rationalOracle_training_measurePreserving I ν hOracle (SharedPilot.sampleBudget x.m)
  have hBits := interpretDiscreteCalibrationBits_measurePreserving (n:=x.n) (m:=x.m) (J:=(innerParameters x).grid)
    ((innerParameters x).targetSchedule.keyLaw x.n) ((innerParameters x).policySchedule.keyLaw x.n)
    (innerParameters x).clockBits
  exact hValues.prod ((MeasurePreserving.id (Instance.uniformPermutationLaw x.n)).prod
    (hTraining.prod ((MeasurePreserving.id _).prod hBits)))

instance (x : DiscreteExecutionParameters) (ν : Fin x.n → Measure ℚ) [∀ i,IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (oracleWorldLaw x ν) := by
  unfold oracleWorldLaw
  infer_instance

noncomputable def oracleHistory {n : ℕ} (order : Equiv.Perm (Fin n)) (values : Fin n → ℚ) (k : Fin n) :
    SharedPilot.ValueHistory n (Fin n) BinaryRational :=
  fun j => if order.symm j<k then some (order.symm j,BinaryRational.ofRat (values j)) else none

lemma oracleHistory_real {n : ℕ} (order : Equiv.Perm (Fin n)) (values : Fin n → ℚ) (k : Fin n) :
    binaryRankHistoryReal (oracleHistory order values k)=rankHistory order (fun j => (values j:ℝ)) k := by
  funext j
  by_cases h : order.symm j<k <;>
    simp only [binaryRankHistoryReal,oracleHistory,rankHistory,h,if_true,if_false,Option.map_some,Option.map_none,
      BinaryRational.ofRat_value]

noncomputable def oracleAction (x : DiscreteExecutionParameters) (w : OracleWorld x) (i : Fin x.n) : Bool :=
  (decision x (prepare x (fun i j => BinaryRational.ofRat (w.2.2.1 i j)) w.2.2.2)
    (w.2.1.symm i) i (BinaryRational.ofRat (w.1 i)) (oracleHistory w.2.1 w.1 (w.2.1.symm i))).1

lemma oracleAction_eq (x : DiscreteExecutionParameters) (w : OracleWorld x) (i : Fin x.n) :
    oracleAction x w i=(learner x).policy.action (worldMap x w).2.2 (worldMap x w).2.1 (worldMap x w).1 i := by
  rcases w with ⟨values,order,rows,bits⟩
  have h := decision_learner x (fun i j => BinaryRational.ofRat (rows i j)) bits (order.symm i) i
    (BinaryRational.ofRat (values i)) (oracleHistory order values (order.symm i))
  simp only [oracleAction,worldMap,Prod.map,id_eq,RankPolicy.action,BinaryRational.ofRat_value,oracleHistory_real] at h ⊢
  exact h

noncomputable def oracleAccepted (x : DiscreteExecutionParameters) (w : OracleWorld x) : Finset (Fin x.n) :=
  Finset.univ.filter (fun i => oracleAction x w i=true)

lemma oracleAccepted_eq (x : DiscreteExecutionParameters) (w : OracleWorld x) :
    oracleAccepted x w=(learner x).policy.accepted (worldMap x w).2.2 (worldMap x w).2.1 (worldMap x w).1 := by
  ext i
  simp only [oracleAccepted,Finset.mem_filter,Finset.mem_univ,true_and,RankPolicy.mem_accepted,oracleAction_eq]

/-- The reward is the first accepted offer; an empty accepted set gives zero. -/
noncomputable def oracleReward (x : DiscreteExecutionParameters) (w : OracleWorld x) : ℝ :=
  ∑ i : Fin x.n,@ite ℝ
    (i∈oracleAccepted x w ∧ ∀ j∈oracleAccepted x w,w.2.1.symm i≤w.2.1.symm j)
    (Classical.propDecidable _) (w.1 i:ℝ) 0

lemma oracleReward_eq (x : DiscreteExecutionParameters) (w : OracleWorld x) :
    oracleReward x w=(learner x).policy.reward (worldMap x w).2.2 (worldMap x w).2.1 (worldMap x w).1 := by
  rcases w with ⟨values,order,rows,bits⟩
  unfold oracleReward RankPolicy.reward RankPolicy.Selects RankPolicy.Reaches
  rw [oracleAccepted_eq]
  rfl

/-- Expected reward agrees with the statistical learner under exactly
the independent oracle and auxiliary-bit experiment. -/
theorem oracleReward_integral (x : DiscreteExecutionParameters) (I : Instance x.n)
    (ν : Fin x.n → Measure ℚ) [∀ i,IsProbabilityMeasure (ν i)]
    (hOracle : ∀ i,Measure.map (fun q : ℚ => (q:ℝ)) (ν i)=I.law i) :
    (∫ w,oracleReward x w ∂oracleWorldLaw x ν)=(learner x).expectedReward I := by
  have h := oracleWorld_measurePreserving x I ν hOracle
  have hLaw := h.hasLaw.integral_comp ((learner x).randomizedPolicy I).measurable_realizedReward.aestronglyMeasurable
  simp_rw [oracleReward_eq]
  exact hLaw

/-- The actual binary program attains the global `C_PS-O(1/m)` ratio,
with constants fixed before the size and all unknown rational oracle laws. -/
theorem oracle_reward_rate : ∃ D : ℝ,0<D ∧ ∃ m₀ : ℕ,2≤m₀ ∧ ∀ (x : DiscreteExecutionParameters),m₀≤x.m →
    ∀ I : Instance x.n,Integrable Instance.maximum I.valuesLaw →
      ∀ (ν : Fin x.n → Measure ℚ) (_hν : ∀ i,IsProbabilityMeasure (ν i)),
      (∀ i,Measure.map (fun q : ℚ => (q:ℝ)) (ν i)=I.law i) →
      (optimalCompetitiveRatio-D/(x.m:ℝ))*I.expectedMaximum≤∫ w,oracleReward x w ∂oracleWorldLaw x ν := by
  obtain ⟨D,hD,m₀,hm₀,h⟩ := SharedPilot.exists_threeBlockFiniteBitLearner_rate
  refine ⟨D,hD,m₀,hm₀,?_⟩
  intro x hm I hI ν hν hOracle
  letI : ∀ i,IsProbabilityMeasure (ν i) :=hν
  rw [oracleReward_integral x I ν hOracle,learner_expectedReward]
  exact h x.n x.m x.positive_n hm I hI

end ProphetSecretary.Statistics.Calibration.SharedPilotRuntime
