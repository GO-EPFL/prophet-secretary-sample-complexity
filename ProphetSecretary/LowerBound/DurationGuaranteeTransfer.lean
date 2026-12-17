import ProphetSecretary.LowerBound.DurationShiftExperiment
import ProphetSecretary.Model.TrainingZeroSimulation
import ProphetSecretary.Reach.GuaranteeScalar

/-!
# A universal reward guarantee under hidden duration weights

The same zero-simulated procedure is used for both signs. Changing the
evaluation coefficients changes neither its observations nor its sample
requests. The comparison is uniform in the number of appended zeros.
-/

open MeasureTheory Set
namespace ProphetSecretary.Model
variable {n N k : ℕ}

/-- A scalar transfer allowing the nonnormalized hidden duration
coefficient. Reward and time are still averaged over training and online
randomness, and the original hard per-marginal budget is preserved. -/
theorem Learner.removedZeros_scalarGap_general (L : Learner (n+N) k)
    {ε H w c : ℝ} (hGuarantee : L.Guarantees (optimalCompetitiveRatio-ε))
    (P : Instance n) (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (hε : 0≤ε) (hN : 0<N) (hw : w∈Icc (0:ℝ) 1) (hc : c∈Icc (0:ℝ) 2) :
    -ε*(H+2)-40/Real.sqrt (N:ℝ)≤
      (L.removeZeros.randomizedPolicy P).scalarObjective P w c-
        optimalCompetitiveRatio*(w*P.expectedMaximum+c) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have h := L.padded_scalarObjective_ge hGuarantee P hH hcap hN hw.1 hc.1
  have hSim := L.removeZeros_scalarObjective P hP hc.1 (w := w)
  have hM := P.expectedMaximum_le_of_bounded hH hcap
  have hBench : w*P.expectedMaximum+c≤H+2 := by
    have hWM := mul_le_mul_of_nonneg_left hM hw.1
    have hWH := mul_le_mul_of_nonneg_right hw.2 hH
    nlinarith only [hWM,hWH,hc.2]
  have hError := mul_le_mul_of_nonneg_left hBench hε
  have hTime : 20*c/Real.sqrt (N:ℝ)≤40/Real.sqrt (N:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hc.2]) (Real.sqrt_nonneg _)
  nlinarith only [h,hSim,hError,hTime]

end ProphetSecretary.Model

namespace ProphetSecretary.LowerBound
open ProphetSecretary.Model

noncomputable def Experiment.trainedDurationShiftedExcess (E : Experiment) (j : ℕ) {k : ℕ}
    (L : Learner (E.size j) k) (θ v : ℝ) : ℝ :=
  E.durationShiftedExcess j (L.randomizedPolicy (E.law j θ)) θ v

/-- The evaluator's hidden shift is analytical. The simulated learner
on original identities is independent of this shift. -/
theorem Experiment.removedZeros_durationShiftedExcess_ge (E : Experiment) (j : ℕ) {N k : ℕ}
    (L : Learner (E.size j+N) k) {ε H : ℝ}
    (hGuarantee : L.Guarantees (optimalCompetitiveRatio-ε)) (hε : 0≤ε) (hH : 0≤H)
    (θ v : ℝ) (hcap : ∀ i,∀ᵐ x ∂(E.law j θ).law i,x≤H) (hN : 0<N)
    (hw : E.weight j∈Icc (0:ℝ) 1) (hc : 1-E.weight j-v∈Icc (0:ℝ) 2) :
    -ε*(H+2)-40/Real.sqrt (N:ℝ)≤E.trainedDurationShiftedExcess j L.removeZeros θ v := by
  have h := L.removedZeros_scalarGap_general hGuarantee (E.law j θ) hH hcap hε hN hw hc
  unfold Experiment.trainedDurationShiftedExcess Experiment.durationShiftedExcess
  convert h using 1
  ring

end ProphetSecretary.LowerBound
