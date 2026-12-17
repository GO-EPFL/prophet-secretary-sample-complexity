import ProphetSecretary.Statistics.Implementation.DiscreteBitInputs
import ProphetSecretary.Statistics.DiscreteCalibratedLearner

/-! # A common continuous-clock source for the exact finite-grid input law -/

open MeasureTheory Set
open scoped BigOperators

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n m J : ℕ} {TSeed PSeed : Type}

abbrev DiscreteRawInput (n m J : ℕ) (TSeed PSeed : Type) :=
  (Fin (J+1) → TSeed) × (DiscreteValidationAux n m J PSeed × ((Fin n → ℝ) × PolicyQueryArray n J PSeed))

noncomputable def discreteRawInputLaw [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) : Measure (DiscreteRawInput n m J TSeed PSeed) :=
  (Measure.pi (fun _ : Fin (J+1) => νT)).prod
    ((Measure.pi (fun _ : Fin m => (Instance.clocksLaw n).prod
      ((policyQueryArrayLaw (n := n) (J := J) νP).prod Instance.uniformClock))).prod
        ((Instance.clocksLaw n).prod (policyQueryArrayLaw νP)))

instance [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    IsProbabilityMeasure (discreteRawInputLaw (n := n) (m := m) (J := J) νT νP) := by
  unfold discreteRawInputLaw
  infer_instance

def discreteRawToCore (p : DiscreteRawInput n m J TSeed PSeed) : DiscreteCalibratedSeed n m J TSeed PSeed :=
  (p.1,p.2.1,p.2.2.2)

lemma discreteRawToCore_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    MeasurePreserving (discreteRawToCore (n := n) (m := m) (J := J)) (discreteRawInputLaw νT νP)
      (discreteCalibratedSeedLaw νT νP) :=
  (MeasurePreserving.id (Measure.pi (fun _ : Fin (J+1) => νT))).prod
    ((MeasurePreserving.id (Measure.pi (fun _ : Fin m => (Instance.clocksLaw n).prod
      ((policyQueryArrayLaw (n := n) (J := J) νP).prod Instance.uniformClock)))).prod
      (measurePreserving_snd : MeasurePreserving Prod.snd
        ((Instance.clocksLaw n).prod (policyQueryArrayLaw (n := n) (J := J) νP)) (policyQueryArrayLaw νP)))

noncomputable def continuousValidationGridPair (N : ℕ) (hN : 0<N) (u : Fin n → ℝ) :
    Equiv.Perm (Fin n) × (Fin n → ℝ) := validationGridPair N (fun i => uniformGridIndex N hN (u i))

lemma continuousValidationGridPair_measurePreserving (n N : ℕ) (hN : 0<N) :
    MeasurePreserving (continuousValidationGridPair (n := n) N hN) (Instance.clocksLaw n)
      (validationGridPairLaw n N hN) := by
  have h := measurePreserving_gridIndexVector n N hN
  refine ⟨(measurable_of_countable (validationGridPair (n := n) N)).comp h.measurable,?_⟩
  rw [show continuousValidationGridPair (n := n) N hN=validationGridPair N ∘
    (fun u : Fin n → ℝ => fun i => uniformGridIndex N hN (u i)) from rfl,
    ←Measure.map_map (measurable_of_countable _) h.measurable,h.map_eq]
  rfl

noncomputable def discreteRawToGrid (N : ℕ) (hN : 0<N) (p : DiscreteRawInput n m J TSeed PSeed) :
    DiscreteRankInput n m J ℝ TSeed PSeed :=
  (p.1,
    ((fun l => (continuousValidationGridPair N hN (p.2.1 l).1,
      ((p.2.1 l).2.1,uniformGridUp N hN (p.2.1 l).2.2))),
      ((fun k => uniformGridRound N hN (Instance.sortedClocks p.2.2.1 k)),p.2.2.2)))

lemma discreteRawToGrid_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    (N : ℕ) (hN : 0<N) :
    MeasurePreserving (discreteRawToGrid (n := n) (m := m) (J := J) N hN)
      (discreteRawInputLaw νT νP) (discreteRankInputLaw νT νP N hN) := by
  have hCoin : MeasurePreserving (uniformGridUp N hN) Instance.uniformClock (upwardUniformGridLaw N hN) :=
    ⟨measurable_uniformGridUp N hN,rfl⟩
  have hTime : MeasurePreserving (fun u : Fin n → ℝ => fun k => uniformGridRound N hN (Instance.sortedClocks u k))
      (Instance.clocksLaw n) (roundedSortedTimesLaw n N hN) := by
    refine ⟨(measurable_roundTimeVector n N hN).comp Instance.measurable_sortedClocks,?_⟩
    rw [roundedSortedTimesLaw,Measure.map_map (measurable_roundTimeVector n N hN) Instance.measurable_sortedClocks]
    rfl
  have hVal := (continuousValidationGridPair_measurePreserving n N hN).prod
    ((MeasurePreserving.id (policyQueryArrayLaw (n := n) (J := J) νP)).prod hCoin)
  have hRows := measurePreserving_pi _ _ (fun _ : Fin m => hVal)
  have hOnline := hTime.prod (MeasurePreserving.id (policyQueryArrayLaw (n := n) (J := J) νP))
  exact (MeasurePreserving.id (Measure.pi (fun _ : Fin (J+1) => νT))).prod (hRows.prod hOnline)

lemma discreteRawToGrid_training_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    (N : ℕ) (hN : 0<N) :
    MeasurePreserving (fun p : Reservoir n (2*m) × DiscreteRawInput n m J TSeed PSeed =>
      (p.1,discreteRawToGrid N hN p.2)) ((P.reservoirLaw (2*m)).prod (discreteRawInputLaw νT νP))
        ((P.reservoirLaw (2*m)).prod (discreteRankInputLaw νT νP N hN)) :=
  (MeasurePreserving.id (P.reservoirLaw (2*m))).prod (discreteRawToGrid_measurePreserving νT νP N hN)

lemma rankReportedDuration_grid {Seed : Type} (π : RankPolicy Seed n) (r : Seed)
    (p : Equiv.Perm (Fin n)) (x s : Fin n → ℝ) (N : ℕ) (hN : 0<N)
    (hs : ∀ k,∃ j : ℕ,j≤N ∧ s k=(j:ℝ)/(N:ℝ)) :
    ∃ j : ℕ,j≤N ∧ π.reportedDuration r p x s=(j:ℝ)/(N:ℝ) := by
  by_cases h : ∃ i,π.Selects r p x i
  · obtain ⟨i,hi⟩ := h
    rw [π.reportedDuration_eq_of_selects r p x s hi]
    exact hs (p.symm i)
  · rw [π.reportedDuration_eq_one_of_no_selection r p x s (by intro i hi; exact h ⟨i,hi⟩)]
    exact ⟨N,le_rfl,by rw [div_self (show (N:ℝ)≠0 by positivity)]⟩

end ProphetSecretary.Statistics.Calibration
