import ProphetSecretary.Statistics.Implementation.CountedDiscretePreparation
import ProphetSecretary.Statistics.CountedOnlineCalibration

/-! # Current-arrival execution of a prepared discrete policy -/

open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n m J : ℕ} {PSeed : Type}

noncomputable def countedArithmeticDiscreteDecision (lo hi : ℝ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (prep : CountedDiscretePreparation ℝ n m J) (t offer : ℝ) (H : History n) (i : Fin n)
    (r : PolicyQueryArray n J PSeed) : Bool × ℕ :=
  countedOnlineCalibrationDecision (familyCoefficient lo hi J) (estimate prep.rows) prep.rows false
    prep.selected t offer H i r

lemma countedArithmeticDiscreteDecision_work (lo hi : ℝ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (prep : CountedDiscretePreparation ℝ n m J) (t offer : ℝ) (H : History n) (i : Fin n)
    (r : PolicyQueryArray n J PSeed) (W : ℕ)
    (hW : ∀ A u z s,(estimate prep.rows A u z s).2≤W) :
    (countedArithmeticDiscreteDecision lo hi estimate prep t offer H i r).2≤
      n*(m+4)+10+(J+1)*(W+2) := countedOnlineCalibrationDecision_work_le _ _ _ _ _ _ _ _ _ _ _ hW

lemma countedArithmeticDiscreteDecision_value (lo hi : ℝ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (q : Reservoir n m) (j : Fin (J+1)) (prep : CountedDiscretePreparation ℝ n m J)
    (hRows : prep.rows=calibratedReservoir q) (hIndex : prep.selected=j)
    (t offer : ℝ) (H : History n) (i : Fin n) (r : PolicyQueryArray n J PSeed) :
    (countedArithmeticDiscreteDecision lo hi estimate prep t offer H i r).1=
      (preparedDiscretePolicy lo hi (fun q A u z s => (estimate q A u z s).1) (q,j)).decide r t i offer H := by
  simp only [countedArithmeticDiscreteDecision,hRows,hIndex,countedOnlineCalibrationDecision,
    Bool.false_eq_true,if_false,preparedDiscretePolicy,discreteFamilyPolicy,cappedHistoryThresholdPolicy]
  by_cases hc : offer=1
  · simp only [hc,if_true,decide_true,true_or]
  · by_cases hp : offer≤0
    · have hn : ¬0<offer := not_lt.mpr hp
      simp only [hc,hp,if_true,if_false,hn,false_and,false_or,decide_false]
    · have hpos : 0<offer := lt_of_not_ge hp
      simp only [hc,hp,if_false,hpos,true_and,false_or]
      rw [onlineContinuationSet_eq,onlineQueryRank_eq,countedPrefixMax_value]
      rfl


end ProphetSecretary.Statistics.Calibration
