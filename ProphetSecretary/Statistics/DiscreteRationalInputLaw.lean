import ProphetSecretary.Statistics.Implementation.BinaryDiscreteLearnerExecution

/-! # The joint input law of rational observation oracles and fair-bit execution -/

set_option synthInstance.maxSize 512
open MeasureTheory
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m J : ℕ}

noncomputable def rationalReservoirLaw (ν : Fin n → Measure ℚ) (k : ℕ) :
    Measure (Fin n → Fin k → ℚ) := Measure.pi (fun i => Measure.pi (fun _ : Fin k => ν i))

instance (ν : Fin n → Measure ℚ) [∀ i,IsProbabilityMeasure (ν i)] (k : ℕ) :
    IsProbabilityMeasure (rationalReservoirLaw ν k) := by
  unfold rationalReservoirLaw
  infer_instance

lemma rationalOracle_values_measurePreserving (I : Instance n) (ν : Fin n → Measure ℚ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (hOracle : ∀ i,Measure.map (fun q : ℚ => (q:ℝ)) (ν i)=I.law i) :
    MeasurePreserving (fun q i => (q i:ℝ)) (Measure.pi ν) I.valuesLaw :=
  measurePreserving_pi _ _ (fun i => ⟨measurable_of_countable _,hOracle i⟩)

lemma rationalOracle_training_measurePreserving (I : Instance n) (ν : Fin n → Measure ℚ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (hOracle : ∀ i,Measure.map (fun q : ℚ => (q:ℝ)) (ν i)=I.law i) (k : ℕ) :
    MeasurePreserving (fun q i j => (q i j:ℝ)) (rationalReservoirLaw ν k) (I.reservoirLaw k) :=
  measurePreserving_pi _ _ (fun i => measurePreserving_pi _ _
    (fun _ => ⟨measurable_of_countable _,hOracle i⟩))

/-- The oracle and all auxiliary words are independent source coordinates.
Their image is exactly the complete training, online and auxiliary law. -/
theorem rationalOracle_discrete_world_measurePreserving (I : Instance n) (ν : Fin n → Measure ℚ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (hOracle : ∀ i,Measure.map (fun q : ℚ => (q:ℝ)) (ν i)=I.law i)
    (T P : FairCallSchedule) (b : ℕ) :
    let Bits := DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)
    MeasurePreserving
      (fun w : (Fin n → ℚ) × (Equiv.Perm (Fin n) × ((Fin n → Fin (2*m) → ℚ) × Bits)) =>
        ((fun i => ((BinaryRational.ofRat (w.1 i)).value:ℝ)),
          (w.2.1,((fun i l => ((BinaryRational.ofRat (w.2.2.1 i l)).value:ℝ)),
            discreteRankInputReal (countedDecodeDiscreteCalibration b w.2.2.2).1))))
      ((Measure.pi ν).prod ((Instance.uniformPermutationLaw n).prod
        ((rationalReservoirLaw ν (2*m)).prod (discreteCalibrationBitsLaw (T.keyLaw n) (P.keyLaw n) b))))
      (I.valuesLaw.prod ((Instance.uniformPermutationLaw n).prod
        ((I.reservoirLaw (2*m)).prod (discreteRankInputLaw (T.keyLaw n) (P.keyLaw n) (2^b) (by positivity))))) := by
  dsimp only
  have hValues := rationalOracle_values_measurePreserving I ν hOracle
  have hTraining := rationalOracle_training_measurePreserving I ν hOracle (2*m)
  have hBits := countedBinaryDiscreteLearner_inputLaw (n:=n) (m:=m) (J:=J) T P b
  have h := hValues.prod ((MeasurePreserving.id (Instance.uniformPermutationLaw n)).prod (hTraining.prod hBits))
  have hF : Prod.map (fun q : Fin n → ℚ => fun i => (q i:ℝ))
      (Prod.map id (Prod.map (fun q : Fin n → Fin (2*m) → ℚ => fun i j => (q i j:ℝ))
        (fun bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n) =>
          discreteRankInputReal (countedDecodeDiscreteCalibration b bits).1)))=
      (fun w : (Fin n → ℚ) × (Equiv.Perm (Fin n) ×
          ((Fin n → Fin (2*m) → ℚ) × DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n))) =>
        ((fun i => ((BinaryRational.ofRat (w.1 i)).value:ℝ)),
          (w.2.1,((fun i l => ((BinaryRational.ofRat (w.2.2.1 i l)).value:ℝ)),
            discreteRankInputReal (countedDecodeDiscreteCalibration b w.2.2.2).1)))) := by
    funext w
    rcases w with ⟨values,order,rows,bits⟩
    dsimp only [Prod.map,id]
    simp only [BinaryRational.ofRat_value]
  rw [hF] at h
  exact h

end ProphetSecretary.Statistics.Calibration
