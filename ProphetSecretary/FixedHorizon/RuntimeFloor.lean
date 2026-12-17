import ProphetSecretary.FixedHorizon.RuntimeFamily
import ProphetSecretary.FixedHorizon.ValidationLearner

/-! # The endpoint of the numerical duration curve -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}

def threshold (lo d s width mix : ℝ) (estimate : ContinuationEstimator n m S)
    (q : Reservoir n m) (j : Fin (J+1)) (r : RunSeed n J S)
    (t : ℝ) (i : Fin n) (H : History n) : ℝ :=
  let a := offset d s width mix (coins r) t H
  familyThreshold (lo+a) (1/4+a) estimate j (calibratedReservoir q,r.1.1) t i H

set_option maxHeartbeats 1400000 in
theorem family_last_duration (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hM : P.expectedMaximum ≤ 1/64) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (lo : ℝ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/8) (s width mix : ℝ)
    (estimate : ContinuationEstimator n m S)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × S))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) (q : Reservoir n m) (hJ : 0<J) :
    7/8 ≤ Validation.duration P (runLaw ν) (family lo d s width mix estimate) q (Fin.last J) := by
  let ξ := runLaw (n:=n) (J:=J) ν
  let T := threshold lo d s width mix estimate q (Fin.last J)
  let π := cappedHistoryThresholdPolicy T
  have hm : π.IsMeasurable :=
    Policy.pullbackSeed_measurable _ (family_measurable lo d s width mix estimate he (Fin.last J))
      (measurable_const (a:=q) |>.prodMk measurable_id)
  let R := RandomizedPolicy.ofRule ξ π hm
  have hVal : MeasurePreserving (fun ω : World n (RunSeed n J S) => ω.1)
      (P.worldLaw ξ) P.valuesLaw := measurePreserving_fst
  have hAe : ∀ᵐ ω ∂P.worldLaw ξ,(1/8:ℝ)*(1-R.realizedDuration ω)≤R.realizedReward ω := by
    filter_upwards [P.world_clocks_mem_unitInterval ξ,hVal.quasiMeasurePreserving.ae P.ae_nonnegative] with ω hu hx
    apply cappedHistoryThresholdPolicy_reward_ge_duration_floor T ω.2.2 ω.1 ω.2.1
      (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) hx hu
    intro i
    let H := history Finset.univ ω.1 ω.2.1 (ω.2.1 i)
    let a := offset d s width mix (coins ω.2.2) (ω.2.1 i) H
    have ha : 1/8 ≤ 1/4 + a := by
      rcases (show a=0 ∨ a=d ∨ a= -d from offset_cases _ _ _ _ _ _ _) with h|h|h <;> linarith
    have h := ProphetSecretary.Statistics.durationFloor_le_nestedContinuation
      (familyCoefficient (lo+a) (1/4+a) J)
      (familyQuery (lo+a) (1/4+a) estimate (calibratedReservoir q,ω.2.2.1.1) (ω.2.1 i) i H)
      (unitRemaining (ω.2.1 i)) (Fin.last J).val
    rw [Fin.val_last,familyCoefficient_last _ _ hJ] at h
    rw [← unitRemaining_eq (hu i)]
    exact (mul_le_mul_of_nonneg_right ha (unitRemaining_range _).1).trans h
  have hInt := integral_mono_ae (((integrable_const (1:ℝ)).sub (R.integrable_realizedDuration P)).const_mul (1/8))
    (R.integrable_realizedReward P hP) hAe
  change (∫ ω,(1/8:ℝ)*(1-R.realizedDuration ω) ∂P.worldLaw R.seedLaw)≤R.expectedReward P at hInt
  rw [integral_const_mul,integral_sub (f:=fun _ => (1:ℝ)) (g:=R.realizedDuration)
    (integrable_const (1:ℝ)) (R.integrable_realizedDuration P),integral_const,probReal_univ,one_smul] at hInt
  have hR := (R.expectedReward_le_maximum P hP).trans hM
  change (1/8:ℝ)*(1-R.expectedDuration P)≤R.expectedReward P at hInt
  have hdur : Validation.duration P (runLaw ν) (family lo d s width mix estimate) q (Fin.last J) =
      R.expectedDuration P := by
    apply integral_congr_ae
    filter_upwards [P.world_clocks_mem_unitInterval ξ] with ω hu
    unfold Validation.times
    rw [show (fun i => unitRamp (ω.2.1 i))=ω.2.1 from funext (fun i => unitRamp_eq (hu i))]
    rfl
  rw [hdur]
  linarith only [hInt,hR]

end

end ProphetSecretary.FixedHorizon.Runtime
