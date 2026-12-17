import ProphetSecretary.FixedHorizon.ValidationLearner
import ProphetSecretary.FixedHorizon.RuntimeFamily
import ProphetSecretary.Reach.TailLifting

/-! # Cap and zero decisions on every raw outcome -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

open ProphetSecretary.FixedHorizon.Runtime

variable (νT : Measure T) (ν : Measure S) [IsProbabilityMeasure νT] [IsProbabilityMeasure ν]
    (lo d s width mix : ℝ) (estimate : ContinuationEstimator n m S)
    (target : Reservoir n m × T → ℝ)
    (hF : ∀ j : Fin (J+1), (family lo d s width mix estimate j).IsMeasurable)
    (ht : Measurable target)

local notation "L" => learner (family lo d s width mix estimate) target hF ht νT (runLaw ν)

theorem numerical_accepts_cap (r : Reservoir n (2*m) × (L).Seed) (x u : Fin n → ℝ) :
    (L).policy.AcceptsReachedCap 1 r x u := by
  intro i _ hx
  unfold Policy.action
  rw [hx]
  obtain ⟨q,y⟩ := r
  rw [learner_decide]
  exact family_accepts_cap _ _ _ _ _ estimate _ _ _ _ _

theorem numerical_rejects_zero (r : Reservoir n (2*m) × (L).Seed)
    (t : ℝ) (i : Fin n) (H : History n) :
    (L).policy.decide r t i 0 H = false := by
  obtain ⟨q,y⟩ := r
  rw [learner_decide]
  exact family_rejects_zero _ _ _ _ _ estimate _ _ _ _ _

end

end ProphetSecretary.FixedHorizon.Validation
