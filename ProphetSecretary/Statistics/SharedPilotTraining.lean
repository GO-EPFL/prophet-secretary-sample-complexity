import ProphetSecretary.Statistics.CalibratedTrainingBlocks
import ProphetSecretary.Statistics.Implementation.ReservoirSplit

/-!
# Training blocks for a shared outer pilot

One block of `m` observations supplies both the cutoff and the scale.
The remaining two independent blocks are the bounded learner's samples.
-/

open MeasureTheory

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

/-- The complete per-distribution sample budget of the shared-pilot construction. -/
def sampleBudget (m : ℕ) : ℕ := m+2*m

lemma sampleBudget_eq (m : ℕ) : sampleBudget m=3*m := by unfold sampleBudget; omega

/-- Split the pilot from the two fresh blocks without resampling the pilot. -/
noncomputable def trainingBlocks (n m : ℕ) :
    Reservoir n (sampleBudget m) ≃ᵐ (Reservoir n m × Reservoir n (2*m)) :=
  outerReservoirSplit n m (2*m)

lemma trainingBlocks_measurePreserving {n : ℕ} (P : Instance n) (m : ℕ) :
    MeasurePreserving (trainingBlocks n m) (P.reservoirLaw (sampleBudget m))
      ((P.reservoirLaw m).prod (P.reservoirLaw (2*m))) :=
  outerReservoirSplit_measurePreserving P m (2*m)

/-- The estimation coordinates and validation profiles are independent
of the shared pilot and of one another. -/
noncomputable def threeBlocks (n m : ℕ) (x : Reservoir n (sampleBudget m)) :
    Reservoir n m × (((Fin n × Fin m) → ℝ) × (Fin m → Fin n → ℝ)) :=
  let q := trainingBlocks n m x
  (q.1,trainingAndValidation q.2)

lemma threeBlocks_measurePreserving {n : ℕ} (P : Instance n) (m : ℕ) :
    MeasurePreserving (threeBlocks n m) (P.reservoirLaw (sampleBudget m))
      ((P.reservoirLaw m).prod ((P.trainingCoordinateLaw m).prod
        (Measure.pi fun _ : Fin m => P.valuesLaw))) :=
  ((MeasurePreserving.id _).prod (trainingAndValidation_measurePreserving P)).comp
    (trainingBlocks_measurePreserving P m)

end ProphetSecretary.Statistics.SharedPilot
