import ProphetSecretary.Statistics.Implementation.CountedDiscretePreparation
import ProphetSecretary.Statistics.DiscreteRankValidation
import ProphetSecretary.Statistics.DiscreteRankLearner

/-! # Exact execution of the rank-annotated discrete preparation -/

open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m J : ℕ} {TSeed PSeed : Type}

noncomputable def countedRankDiscretePrepare (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ×ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (y : Reservoir n (2*m)) (r : DiscreteRankInput n m J ℝ TSeed PSeed) : CountedDiscretePreparation ℝ n m J :=
  let data := trainingAndValidation y
  let q := reservoirCoordinates.symm data.1
  countedDiscretePreparation lo hi (calibratedCountCutoff m) target estimate q r.1
    (fun l => ((r.2.1 l).1.1,data.2 l,(r.2.1 l).1.2,(r.2.1 l).2.1))
    (fun l => (r.2.1 l).2.2)

lemma countedRankDiscretePrepare_rows [NeZero m] (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ×ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (y : Reservoir n (2*m)) (r : DiscreteRankInput n m J ℝ TSeed PSeed) :
    (countedRankDiscretePrepare lo hi target estimate y r).rows=
      calibratedReservoir (reservoirCoordinates.symm (trainingAndValidation y).1) :=
  countedDiscretePreparation_rows _ _ _ _ _ _ _ _

lemma countedRankDiscretePrepare_selected [NeZero m] (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ×ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ×ℕ)
    (y : Reservoir n (2*m)) (r : DiscreteRankInput n m J ℝ TSeed PSeed) :
    (countedRankDiscretePrepare lo hi target estimate y r).selected=
      (prepareRankDiscreteCalibration lo hi (fun q z s => (target q z s).1)
        (fun q A u z s => (estimate q A u z s).1) (y,r)).2 := by
  let data := trainingAndValidation y
  let q := reservoirCoordinates.symm data.1
  let E := fun q A u z s => (estimate q A u z s).1
  let profile := fun l : Fin m => ((r.2.1 l).1.1,data.2 l,(r.2.1 l).1.2,(r.2.1 l).2.1)
  let duration := fun l j => discreteRankDuration lo hi E q (data.2 l,r.2.1 l) j
  have h := countedDiscretePreparation_selected lo hi target estimate q r.1 profile
    (fun l => (r.2.1 l).2.2) duration ?_
  · exact h
  · intro l j
    let a := calibratedReservoir q
    let out := countedRankValidationMemo (familyCoefficient lo hi J) (estimate a) a false
      (profile l).1 (profile l).2.1 (profile l).2.2.1 (profile l).2.2.2
    have hSize : out.1.size=J+1 := countedRankValidationMemo_size _ _ _ _ _ _ _ _
    have hj : j.val<out.1.size := by rw [hSize]; exact j.isLt
    change (out.1[j.val]?).getD 1=duration l j
    rw [Array.getElem?_eq_getElem hj,Option.getD_some]
    have hDur := countedRankDiscreteValidationMemo_eq_reportedDuration lo hi E
      (fun A u z s => (estimate a A u z s).2) q (profile l).1 (profile l).2.1
      (profile l).2.2.1 (profile l).2.2.2 j
    convert hDur using 1
    rfl

end ProphetSecretary.Statistics.Calibration
