import ProphetSecretary.FixedHorizon.TargetUniform
import ProphetSecretary.Statistics.DiscreteTargetMoments

/-! # Passing from the exact target to the target used by the learner -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
variable {n m J : ℕ} [NeZero m] {T : Type} [MeasurableSpace T]

noncomputable def targetLaw (P : Instance n) (m J : ℕ) (ν : Measure T) :=
  (P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => ν))

omit [NeZero m] in
instance targetLaw_probability (P : Instance n) (ν : Measure T) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (targetLaw P m J ν) := by unfold targetLaw; infer_instance

def TargetConfidence (P : Instance n) (ν : Measure T) (lo : ℝ) (J : ℕ)
    (estimate : DiscreteTargetEstimator n m T) : Prop :=
  ∀ j : Fin (J+1),∀ᵐ q ∂P.reservoirLaw m,
    ν.real {s | 1/(m:ℝ)< |estimate (calibratedReservoir q) (familyCoefficient lo (1/4) J j.val) s-
      optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1
        (familyCoefficient lo (1/4) J j.val)|}≤1/((m:ℝ)^2*(J+1))

noncomputable def targetPenalty (lo : ℝ) (estimate : DiscreteTargetEstimator n m T)
    (p : ((Fin n × Fin m) → ℝ) × (Fin (J+1) → T)) : ℝ :=
  if p ∈ targetErrorBadEvent m (coordinateTargetQueryFailure lo (1/4) estimate) then 1 else 0

theorem target_transfer (P : Instance n) (ν : Measure T) [IsProbabilityMeasure ν]
    {lo : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hm : 2 ≤ m)
    (hcount : P.positiveCount ≤ 2*Real.log (m:ℝ))
    (hJ : 0 < J) (hsize : (m:ℝ)*(1/4-lo) ≤ J)
    (f : DiscreteTargetEstimator n m T)
    (hf : Measurable (fun p : Reservoir n m × (ℝ × T) => f p.1 p.2.1 p.2.2))
    (hconf : TargetConfidence P ν lo J f) :
    let D := targetLaw P m J ν
    let ρ := coordinateDiscreteTarget (J:=J) lo (1/4) f
    let B := targetPenalty (J:=J) lo f
    Integrable ρ D ∧ Integrable B D ∧ (∫ x, B x ∂D) ≤ 2/m ∧
      (∀ x, optimalCompetitiveRatio - B x ≤ ρ x) ∧
      (∫ a, empiricalTarget lo (1/4) a ∂P.trainingCoordinateLaw m) - 2/m ≤ ∫ x, ρ x ∂D := by
  let D := targetLaw P m J ν
  let ρ := coordinateDiscreteTarget (J:=J) lo (1/4) f
  let E := targetErrorBadEvent m (coordinateTargetQueryFailure (J:=J) lo (1/4) f)
  let B := targetPenalty (J:=J) lo f
  have hz : ∀ j : Fin (J+1),0≤familyCoefficient lo (1/4) J j.val :=
    fun j => hlo.le.trans (familyCoefficient_range hl _ _).1
  have hq := measurableSet_coordinateTargetQueryFailure lo (1/4) f hf hz
  have hE := measurableSet_targetErrorBadEvent hq
  have hprob := targetErrorBadEvent_probability P hm hcount
    (Measure.pi (fun _ : Fin (J+1) => ν)) hq
    (coordinateTargetQueryFailure_probability P ν lo (1/4) f hf hz hconf)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hB : Integrable B D := (integrable_const (1:ℝ)).indicator hE
  have hmean : (∫ x,B x ∂D) ≤ 2/m := by
    have he : (∫ x,B x ∂D) = D.real E := integral_indicator_one hE
    rw [he]
    apply hprob.trans
    have h2 := one_div_le_one_div_of_le (by linarith : (0:ℝ) < m)
      (by nlinarith only [h1] : (m:ℝ) ≤ (m:ℝ)^2)
    linarith only [h2,show 2/(m:ℝ) = 1/m + 1/m by ring]
  have hρ : Integrable ρ D := by
    apply Integrable.of_bound (measurable_coordinateDiscreteTarget lo (1/4) f hf).aestronglyMeasurable 1
    filter_upwards with x
    have h : ρ x ∈ Icc (1/2:ℝ) (3/4) := computedDiscreteTarget_range _ _ _ _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [h.1] : 0 ≤ ρ x)]
    linarith only [h.2]
  have hpoint (x : ((Fin n × Fin m) → ℝ) × (Fin (J+1) → T)) : empiricalTarget lo (1/4) x.1 - B x ≤ ρ x := by
    by_cases hx : x ∈ E
    · have h1 : B x = 1 := if_pos hx
      have h2 : 1/2 ≤ ρ x := (computedDiscreteTarget_range _ _ _ _ _).1
      unfold empiricalTarget
      linarith only [h1,h2,min_le_left (3/4:ℝ) ((trainingInstance x.1).intervalScalarRatio lo (1/4))]
    have hnot := not_or.mp hx
    have hY : calibratedReservoir (reservoirCoordinates.symm x.1) = reservoirCoordinates.symm x.1 := by
      unfold calibratedReservoir
      simpa only [MeasurableEquiv.apply_symm_apply] using if_pos (le_of_not_gt hnot.1)
    have hAcc := (computedDiscreteTarget_accuracy hlo hl hJ hsize f
      (reservoirCoordinates.symm x.1) x.2 hnot.2).1
    rw [hY] at hAcc
    rw [show B x = 0 from if_neg hx, sub_zero]
    exact hAcc
  refine ⟨hρ,hB,hmean,?_,?_⟩
  · intro x
    apply le_trans _ (hpoint x)
    exact sub_le_sub_right (le_min optimalCompetitiveRatio_le_threeQuarters
      ((trainingInstance x.1).intervalScalarRatio_bounds (totalEmpiricalInstance_integrable _) hlo hl).1) _
  · have hp : MeasurePreserving Prod.fst D (P.trainingCoordinateLaw m) := measurePreserving_fst
    have hi := hp.integrable_comp_of_integrable (empiricalTarget_integrable P hlo hl)
    have ht := integral_mono (hi.sub hB) hρ hpoint
    rw [integral_sub' hi hB, hp.hasLaw.integral_comp
      (measurable_empiricalTarget hlo hl).aestronglyMeasurable] at ht
    exact (sub_le_sub_left hmean _).trans ht

end ProphetSecretary.FixedHorizon
