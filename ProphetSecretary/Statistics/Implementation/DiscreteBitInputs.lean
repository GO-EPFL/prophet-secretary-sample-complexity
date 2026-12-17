import ProphetSecretary.Statistics.CalibrationRankDecode
import ProphetSecretary.Probability.UpwardUniformGrid

/-!
# The independent finite-bit inputs of discrete calibration

Each validation profile uses one vector of labeled grid timestamps, one
query array and one independent upward-grid comparison coin. The online
phase has an independent sorted timestamp vector and query array. The
validation permutation and its sorted times retain their joint grid law.
-/

open MeasureTheory Set
open scoped BigOperators

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n m J : ℕ} {TSeed PSeed : Type}

abbrev DiscreteRankValidationAux (n J : ℕ) (K PSeed : Type) :=
  (Equiv.Perm (Fin n) × (Fin n → K)) × (PolicyQueryArray n J PSeed × K)
abbrev DiscreteRankInput (n m J : ℕ) (K TSeed PSeed : Type) :=
  (Fin (J+1) → TSeed) × ((Fin m → DiscreteRankValidationAux n J K PSeed) ×
    ((Fin n → K) × PolicyQueryArray n J PSeed))
abbrev DiscreteCalibrationBits (n m J b : ℕ) (TSeed PSeed : Type) :=
  (Fin (J+1) → TSeed) ×
    ((Fin m → (RankCalibrationClockBits n b × (PolicyQueryArray n J PSeed × (Fin b → Bool)))) ×
      (RankCalibrationClockBits n b × PolicyQueryArray n J PSeed))

noncomputable def discreteCalibrationBitsLaw [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) (b : ℕ) :
    Measure (DiscreteCalibrationBits n m J b TSeed PSeed) :=
  (Measure.pi (fun _ : Fin (J+1) => νT)).prod
    ((Measure.pi (fun _ : Fin m => (rankCalibrationClockBitsLaw n b).prod
      ((policyQueryArrayLaw (n := n) (J := J) νP).prod (fairBitVectorLaw b)))).prod
        ((rankCalibrationClockBitsLaw n b).prod (policyQueryArrayLaw νP)))

instance [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] (b : ℕ) :
    IsProbabilityMeasure (discreteCalibrationBitsLaw (n := n) (m := m) (J := J) νT νP b) := by
  unfold discreteCalibrationBitsLaw
  infer_instance

noncomputable def validationGridPair (N : ℕ) (v : Fin n → Fin N) :
    Equiv.Perm (Fin n) × (Fin n → ℝ) :=
  ((countedValidationKeyPermutation v).1,sortedGridValues N v)

noncomputable def validationGridPairLaw (n N : ℕ) (hN : 0<N) :
    Measure (Equiv.Perm (Fin n) × (Fin n → ℝ)) :=
  (gridIndexVectorLaw n N hN).map (validationGridPair N)

instance (n N : ℕ) (hN : 0<N) : IsProbabilityMeasure (validationGridPairLaw n N hN) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

noncomputable def dyadicValidationGridPair (b : ℕ) (v : RankCalibrationClockBits n b) :
    Equiv.Perm (Fin n) × (Fin n → ℝ) := validationGridPair (2^b) (fun i => fairBitsIndex b (v i))

lemma dyadicValidationGridPair_measurePreserving (n b : ℕ) :
    MeasurePreserving (dyadicValidationGridPair (n := n) b) (rankCalibrationClockBitsLaw n b)
      (validationGridPairLaw n (2^b) (by positivity)) := by
  have h := measurePreserving_fairIndexVector n b
  refine ⟨(measurable_of_countable (validationGridPair (n := n) (2^b))).comp h.measurable,?_⟩
  rw [show dyadicValidationGridPair (n := n) b=validationGridPair (2^b) ∘
    (fun v : RankCalibrationClockBits n b => fun i => fairBitsIndex b (v i)) from rfl,
    ←Measure.map_map (measurable_of_countable _) h.measurable]
  dsimp only [rankCalibrationClockBitsLaw]
  rw [h.map_eq]
  rfl

noncomputable def discreteRankInputLaw [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) (N : ℕ) (hN : 0<N) :
    Measure (DiscreteRankInput n m J ℝ TSeed PSeed) :=
  (Measure.pi (fun _ : Fin (J+1) => νT)).prod
    ((Measure.pi (fun _ : Fin m => (validationGridPairLaw n N hN).prod
      ((policyQueryArrayLaw (n := n) (J := J) νP).prod (upwardUniformGridLaw N hN)))).prod
        ((roundedSortedTimesLaw n N hN).prod (policyQueryArrayLaw νP)))

instance [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    (N : ℕ) (hN : 0<N) :
    IsProbabilityMeasure (discreteRankInputLaw (n := n) (m := m) (J := J) νT νP N hN) := by
  unfold discreteRankInputLaw
  infer_instance

noncomputable def interpretDiscreteCalibrationBits (b : ℕ)
    (v : DiscreteCalibrationBits n m J b TSeed PSeed) : DiscreteRankInput n m J ℝ TSeed PSeed :=
  (v.1,(fun l => (dyadicValidationGridPair b (v.2.1 l).1,
    (v.2.1 l).2.1,((countedUpwardDyadicUniform b (v.2.1 l).2.2).1:ℝ))),
    ((fun k => ((countedDyadicSortedClocks b v.2.2.1).1 k:ℝ)),v.2.2.2))

/-- Exact input-law correspondence for the complete finite-bit reservoir.
The two factors of each validation clock pair are not assumed independent. -/
lemma interpretDiscreteCalibrationBits_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] (b : ℕ) :
    MeasurePreserving (interpretDiscreteCalibrationBits (n := n) (m := m) (J := J) b)
      (discreteCalibrationBitsLaw νT νP b) (discreteRankInputLaw νT νP (2^b) (by positivity)) := by
  have hCoin : MeasurePreserving (fun v => ((countedUpwardDyadicUniform b v).1:ℝ))
      (fairBitVectorLaw b) (upwardUniformGridLaw (2^b) (by positivity)) :=
    ⟨measurable_of_countable _,map_countedUpwardDyadicUniform b⟩
  have hClock : MeasurePreserving (fun v : RankCalibrationClockBits n b =>
      fun k => ((countedDyadicSortedClocks b v).1 k:ℝ)) (rankCalibrationClockBitsLaw n b)
        (roundedSortedTimesLaw n (2^b) (by positivity)) :=
    ⟨measurable_of_countable _,map_countedDyadicSortedClocks n b⟩
  have hVal := (dyadicValidationGridPair_measurePreserving n b).prod
    ((MeasurePreserving.id (policyQueryArrayLaw (n := n) (J := J) νP)).prod hCoin)
  have hRows := measurePreserving_pi _ _ (fun _ : Fin m => hVal)
  have hOnline := hClock.prod (MeasurePreserving.id (policyQueryArrayLaw (n := n) (J := J) νP))
  exact (MeasurePreserving.id (Measure.pi (fun _ : Fin (J+1) => νT))).prod (hRows.prod hOnline)

lemma validationGridPair_eq_ideal {N : ℕ} (hN : 0<N) (u : Fin n → ℝ)
    (hu : Function.Injective (fun i => uniformGridIndex N hN (u i))) :
    validationGridPair N (fun i => uniformGridIndex N hN (u i))=
      (Instance.arrivalPermutation u,fun k => uniformGridRound N hN (Instance.sortedClocks u k)) := by
  apply Prod.ext
  · exact roundedValidationPermutation_eq_of_distinct hN u hu
  · exact sortedGridValues_eq_round_sorted hN u (fun _ _ h => hu (congrArg (uniformGridIndex N hN) h))

lemma validationGridPair_mismatch_probability (n N : ℕ) (hN : 0<N) :
    (Instance.clocksLaw n).real {u | validationGridPair N (fun i => uniformGridIndex N hN (u i))≠
      (Instance.arrivalPermutation u,fun k => uniformGridRound N hN (Instance.sortedClocks u k))}≤
      ((n:ℝ)*((n:ℝ)-1))/(2*(N:ℝ)) := by
  refine (measureReal_mono ?_).trans (roundedUniform_collision_probability n N hN)
  intro u hu hDistinct
  exact hu (validationGridPair_eq_ideal hN u hDistinct)

end ProphetSecretary.Statistics.Calibration
