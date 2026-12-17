import ProphetSecretary.Statistics.Implementation.DiscreteOnlineExecution
import ProphetSecretary.Statistics.Implementation.CountedDiscretePreparation
import ProphetSecretary.Statistics.DiscreteClockExecution
import ProphetSecretary.Statistics.ArithmeticLearningWork

/-! # Arithmetic execution of the discrete preparation and online decision -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m J : ℕ} {TSeed PSeed : Type}

noncomputable def countedArithmeticDiscretePrepare (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ × ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (q : Reservoir n m) (x clocks : Fin m → Fin n → ℝ) (rT : Fin (J+1) → TSeed)
    (rP : Fin m → PolicyQueryArray n J PSeed) (coin : Fin m → ℝ) : CountedDiscretePreparation ℝ n m J :=
  let profile := countedArithmeticValidationProfiles x clocks rP
  let prep := countedDiscretePreparation lo hi (calibratedCountCutoff m) target estimate q rT profile.1 coin
  {prep with work := prep.work+profile.2+3}

lemma countedArithmeticDiscretePrepare_work (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ × ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (q : Reservoir n m) (x clocks : Fin m → Fin n → ℝ) (rT : Fin (J+1) → TSeed)
    (rP : Fin m → PolicyQueryArray n J PSeed) (coin : Fin m → ℝ) (WT WP : ℕ)
    (hT : ∀ z s,(target (discreteStoredInput (calibratedCountCutoff m) q) z s).2≤WT)
    (hP : ∀ A u z s,(estimate (discreteStoredInput (calibratedCountCutoff m) q) A u z s).2≤WP) :
    (countedArithmeticDiscretePrepare lo hi target estimate q x clocks rT rP coin).work≤
      discretePreparationWorkBound n m J WT WP+arithmeticValidationProfilesBound n m+3 :=
  Nat.add_le_add_right (Nat.add_le_add (countedDiscretePreparation_work _ _ _ _ _ _ _ _ _ WT WP hT hP)
    (countedArithmeticValidationProfiles_work x clocks rP)) 3

lemma countedArithmeticDiscretePrepare_selected [NeZero m] (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ × ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (q : Reservoir n m) (x clocks : Fin m → Fin n → ℝ) (rT : Fin (J+1) → TSeed)
    (rP : Fin m → PolicyQueryArray n J PSeed) (coin : Fin m → ℝ)
    (hClocks : ∀ l,Function.Injective (clocks l)) (hUnit : ∀ l i,clocks l i∈Ico (0:ℝ) 1) :
    (countedArithmeticDiscretePrepare lo hi target estimate q x clocks rT rP coin).selected=
      discreteSelectedPolicyIndex
        (fun l => orderedDurationIndex
          (discreteValidationTimes lo hi (fun q A u z s => (estimate q A u z s).1) q (x l,clocks l,rP l)) (coin l))
        (computedDiscreteTarget lo hi (fun q z s => (target q z s).1) q rT) := by
  apply countedDiscretePreparation_selected
  intro l j
  let a := calibratedReservoir q
  let value := fun q A u z s => (estimate q A u z s).1
  let work := fun A u z s => (estimate a A u z s).2
  have hProfile : (countedArithmeticValidationProfiles x clocks rP).1 l=
      ((countedArrivalOrder (clocks l)).1,x l,clocks l ∘ (countedArrivalOrder (clocks l)).1,rP l) := by
    simp [countedArithmeticValidationProfiles,Vector.get,Function.comp_def]
  rw [hProfile]
  exact countedSortedDiscreteValidation_duration lo hi value work q (x l) (clocks l) (rP l) j
    (hClocks l) (hUnit l)

end ProphetSecretary.Statistics.Calibration
