import ProphetSecretary.LowerBound.DurationShiftExperiment
import ProphetSecretary.Model.DurationMeanStability
import ProphetSecretary.Model.BoundedScoreExpectations
import ProphetSecretary.Stability.DurationScoreStability

/-!
# Uniform response controls for the duration-shift experiment

The base optimizer is fixed. Mean-duration response differences are of
square-root order in base regret, while their complete-score derivatives
are of fourth-root order. The scalar-excess derivative needs only a
uniform bound. All constants depend on the fixed cap, weight margin and
score information, never on the finite size or competing policy.
-/

open MeasureTheory Set
namespace ProphetSecretary.LowerBound
open ProphetSecretary.Model ProphetSecretary.Probability

/-- The three response estimates used before averaging the hidden sign. -/
theorem likelihoodExperiment_duration_controls (sizes : ℕ → ℕ) (P : ∀ j,Instance (sizes j))
    {H I α : ℝ} (hH : 0≤H) (hα : 0<α)
    (hCap : ∀ j i,∀ᵐ x ∂(P j).law i,x≤H)
    (g : ∀ j,Fin (sizes j) → ℝ → ℝ) (hg : ∀ j i,Measurable (g j i))
    (hb : ∀ j i x,|g j i x|≤1) (hm : ∀ j i,(∫ x,g j i x ∂(P j).law i)=0)
    (w : ℕ → ℝ) (hw : ∀ j,w j∈Icc α (1-α)) (hInfo : ∀ j,information (P j).law (g j)≤I)
    (j : ℕ) (π πopt : RandomizedPolicy (sizes j))
    (hOpt : πopt.scalarObjective (P j) (w j) (1-w j)=optimalScalarValue (P j) (w j) (1-w j)) :
    let E := likelihoodExperiment sizes P g hg (fun j i => Filter.Eventually.of_forall (hb j i)) hm w
    |deriv (E.baseWeightGap j π) 0|≤(2*H+1)*Real.sqrt I ∧
      (E.durationExcess j π 0-E.durationExcess j πopt 0)^2≤(8/α)*E.scalarRegret j π ∧
      |deriv (E.durationExcess j π) 0-deriv (E.durationExcess j πopt) 0|≤
        (Real.sqrt I*Real.sqrt (Real.sqrt (8/α)))*Real.sqrt (Real.sqrt (E.scalarRegret j π)) := by
  let hba : ∀ (j : ℕ) (i : Fin (sizes j)),∀ᵐ x ∂(P j).law i,|g j i x|≤1 :=
    fun j i => Filter.Eventually.of_forall (hb j i)
  let E := likelihoodExperiment sizes P g hg hba hm w
  let r := optimalScalarValue (P j) (w j) (1-w j)-π.scalarObjective (P j) (w j) (1-w j)
  have hP := (P j).integrable_maximum_of_bounded (hCap j)
  have hw0 : 0<w j := hα.trans_le (hw j).1
  have hcα : α≤1-w j := by linarith only [(hw j).2]
  have hc0 : 0<1-w j := hα.trans_le hcα
  have hwU (l : ℕ) : w l∈Icc (0:ℝ) 1 := ⟨hα.le.trans (hw l).1,by linarith only [(hw l).2,hα]⟩
  have hr : 0≤r := sub_nonneg.mpr (scalarObjective_le_optimal π (P j) hP hw0.le hc0.le)
  have hRegret : E.scalarRegret j π=r := by
    unfold Experiment.scalarRegret
    rw [likelihoodExperiment_law_zero sizes P g hg hba hm w j]
    rfl
  have hA : |deriv (E.baseWeightGap j π) 0|≤(2*H+1)*Real.sqrt I := by
    rw [likelihoodExperiment_gap_deriv sizes P hH hCap g hg hba hm w hwU j π]
    exact (π.normalizedScoreResponse_abs_le (P j) hH (hCap j) (hwU j) (g j) (hg j) (hba j) (hm j)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hInfo j)) (by positivity))
  have hB : (E.durationExcess j π 0-E.durationExcess j πopt 0)^2≤(8/α)*E.scalarRegret j π := by
    rw [Experiment.durationExcess_difference,likelihoodExperiment_law_zero sizes P g hg hba hm w j,hRegret]
    calc
      _ ≤ 8*r/(1-w j) := π.durationMean_square_regret_le πopt (P j) hP hw0 hc0 hOpt
      _ ≤ 8*r/α := div_le_div_of_nonneg_left (by positivity) hα hcα
      _ = _ := by ring
  have hD : |deriv (E.durationExcess j π) 0-deriv (E.durationExcess j πopt) 0|≤
      (Real.sqrt I*Real.sqrt (Real.sqrt (8/α)))*Real.sqrt (Real.sqrt (E.scalarRegret j π)) := by
    rw [likelihoodExperiment_durationExcess_deriv sizes P hH hCap g hg hba hm w j π,
      likelihoodExperiment_durationExcess_deriv sizes P hH hCap g hg hba hm w j πopt,hRegret]
    have hS := π.durationScore_regret_bound πopt (P j) hP hw0 hc0 hOpt (g j) (hg j) (hb j) (hm j)
    have hDiv : 8*r/(1-w j)≤(8/α)*r := by
      calc
        _ ≤ 8*r/α := div_le_div_of_nonneg_left (by positivity) hα hcα
        _ = _ := by ring
    have hRoot : Real.sqrt (Real.sqrt ((8/α)*r))=Real.sqrt (Real.sqrt (8/α))*Real.sqrt (Real.sqrt r) := by
      rw [Real.sqrt_mul (show 0≤8/α by positivity) r,Real.sqrt_mul (Real.sqrt_nonneg (8/α))]
    have hScale := mul_le_mul (Real.sqrt_le_sqrt (hInfo j))
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hDiv)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h := hS.trans hScale
    rw [hRoot] at h
    simpa only [mul_assoc] using h
  exact ⟨hA,hB,hD⟩

end ProphetSecretary.LowerBound
