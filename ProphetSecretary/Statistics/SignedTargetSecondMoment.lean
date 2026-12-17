import ProphetSecretary.Statistics.SignedTargetError

/-! # Second moment and actual bad-event probability for the target error -/

set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ} [NeZero m] {Seed : Type*} [MeasurableSpace Seed]

/-- The same signed target error has dimension-free inverse-linear second moment. -/
theorem targetSignedError_secondMoment (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo z : ℝ} (hlo : 0<lo) (hz : lo≤z)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {E : Set ((((Fin n × Fin m) → ℝ) × Seed))}
    (hE : MeasurableSet E) (hBad : ((P.trainingCoordinateLaw m).prod ν).real E≤1/(m:ℝ)+1/(m:ℝ)^2) :
    (∫ v,targetSignedError P lo z E v^2 ∂(P.trainingCoordinateLaw m).prod ν)≤
      targetSignedErrorSecondMomentConstant lo/(m:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hcap
  let d := 3/((m:ℝ)*lo)
  have hp : MeasurePreserving (Prod.fst : (((Fin n × Fin m) → ℝ) × Seed) → ((Fin n × Fin m) → ℝ))
      ((P.trainingCoordinateLaw m).prod ν) (P.trainingCoordinateLaw m) := measurePreserving_fst
  have hW2 := integrable_fixedReferenceRatioError_pow (m:=m) P hP (hlo.trans_le hz) 2
  have hWJ : Integrable (fun v : (((Fin n × Fin m) → ℝ) × Seed) => fixedReferenceRatioError P z v.1^2)
      ((P.trainingCoordinateLaw m).prod ν) := hp.integrable_comp_of_integrable hW2
  have hFlag : Integrable (fun v : (((Fin n × Fin m) → ℝ) × Seed) => if v∈E then (1:ℝ) else 0) ((P.trainingCoordinateLaw m).prod ν) :=
    Integrable.of_bound (Measurable.ite hE measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun v => by split_ifs <;> norm_num))
  have hMap : (∫ v : (((Fin n × Fin m) → ℝ) × Seed),fixedReferenceRatioError P z v.1^2 ∂(P.trainingCoordinateLaw m).prod ν)=
      (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceRatioError P z a^2 ∂P.trainingCoordinateLaw m) := by
    rw [integral_prod _ hWJ]
    simp only [integral_const,probReal_univ,one_smul]
  have hFlagMean : (∫ v : (((Fin n × Fin m) → ℝ) × Seed),if v∈E then (1:ℝ) else 0 ∂(P.trainingCoordinateLaw m).prod ν)=
      ((P.trainingCoordinateLaw m).prod ν).real E := by
    simpa only [Set.indicator_apply,Pi.one_apply] using integral_indicator_one (μ:=(P.trainingCoordinateLaw m).prod ν) hE
  have hThree (a b c : ℝ) : (a+b+c)^2≤3*(a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have hPoint (v : (((Fin n × Fin m) → ℝ) × Seed)) : targetSignedError P lo z E v^2≤
      3*(fixedReferenceRatioError P z v.1^2+d^2+(if v∈E then (1:ℝ) else 0)) := by
    have h := hThree (fixedReferenceRatioError P z v.1) d (if v∈E then 1 else 0)
    simpa only [targetSignedError,d,ite_pow,one_pow,zero_pow (by decide : 2≠0)] using h
  have h := integral_mono (integrable_targetSignedError_pow P hP hlo hz ν hE 2)
    (((hWJ.add (integrable_const (d^2))).add hFlag).const_mul 3) hPoint
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add (f:=fun v : (((Fin n × Fin m) → ℝ) × Seed) => fixedReferenceRatioError P z v.1^2+d^2)
      (g:=fun v => if v∈E then 1 else 0) (hWJ.add (integrable_const _)) hFlag,
    integral_add (f:=fun v : (((Fin n × Fin m) → ℝ) × Seed) => fixedReferenceRatioError P z v.1^2)
      (g:=fun _ => d^2) hWJ (integrable_const _),hMap,hFlagMean] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have hm : (1:ℝ)≤m := by exact_mod_cast (NeZero.pos m)
  have hInv : 1/(m:ℝ)^2≤1/(m:ℝ) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hd2 : d^2≤9/(lo^2*(m:ℝ)) := by
    have hScaled := mul_le_mul_of_nonneg_left hInv (show 0≤9/lo^2 by positivity)
    calc
      d^2 = (9/lo^2)*(1/(m:ℝ)^2) := by dsimp only [d]; ring
      _ ≤ (9/lo^2)*(1/(m:ℝ)) := hScaled
      _ = _ := by ring
  have hPe : ((P.trainingCoordinateLaw m).prod ν).real E≤2/(m:ℝ) :=
    hBad.trans ((add_le_add (le_refl (1/(m:ℝ))) hInv).trans_eq (by ring))
  have hWBound := fixedReferenceRatioError_secondMoment (m:=m) P hcap hlo hz
  have hBound := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hWBound hd2) hPe) (by norm_num : (0:ℝ)≤3)
  exact h.trans (hBound.trans_eq (by unfold targetSignedErrorSecondMomentConstant; ring))

noncomputable def targetErrorBadEvent (m : ℕ) [NeZero m]
    (B : Set ((((Fin n × Fin m) → ℝ) × Seed))) : Set ((((Fin n × Fin m) → ℝ) × Seed)) :=
  {v | calibratedCountCutoff m<empiricalPositiveCount v.1}∪B

lemma measurableSet_targetErrorBadEvent {B : Set ((((Fin n × Fin m) → ℝ) × Seed))} (hB : MeasurableSet B) :
    MeasurableSet (targetErrorBadEvent m B) :=
  (measurableSet_lt measurable_const (measurable_empiricalPositiveCount.comp measurable_fst)).union hB

/-- Count cutoff and inaccurate target queries form the manuscript's one bad event. -/
theorem targetErrorBadEvent_probability (P : Instance n) (hm : 2≤m)
    (hCount : P.positiveCount≤2*Real.log (m:ℝ)) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {B : Set ((((Fin n × Fin m) → ℝ) × Seed))} (_hB : MeasurableSet B)
    (hBadQuery : ((P.trainingCoordinateLaw m).prod ν).real B≤1/(m:ℝ)^2) :
    ((P.trainingCoordinateLaw m).prod ν).real (targetErrorBadEvent m B)≤1/(m:ℝ)+1/(m:ℝ)^2 := by
  have hp : MeasurePreserving (Prod.fst : (((Fin n × Fin m) → ℝ) × Seed) → ((Fin n × Fin m) → ℝ))
      ((P.trainingCoordinateLaw m).prod ν) (P.trainingCoordinateLaw m) := measurePreserving_fst
  have hCut : MeasurableSet {a : (Fin n × Fin m) → ℝ | calibratedCountCutoff m<empiricalPositiveCount a} :=
    measurableSet_lt measurable_const measurable_empiricalPositiveCount
  have hMap := congrArg ENNReal.toReal (hp.measure_preimage hCut.nullMeasurableSet)
  change ((P.trainingCoordinateLaw m).prod ν).real {v | calibratedCountCutoff m<empiricalPositiveCount v.1}=
    (P.trainingCoordinateLaw m).real {a | calibratedCountCutoff m<empiricalPositiveCount a} at hMap
  unfold targetErrorBadEvent
  exact (measureReal_union_le _ _).trans (add_le_add (hMap.trans_le (calibratedInput_cutoff_probability_le_inverse P hm hCount)) hBadQuery)

end ProphetSecretary.Statistics.Calibration
