import ProphetSecretary.Statistics.FixedReferenceRatioMoments
import ProphetSecretary.Statistics.CalibratedInputProbability

/-!
# The signed numerical-target error

The auxiliary seed contains fresh target-query randomness. Its law is
independent of the first training block. The error adds the deterministic
numerical tolerance and one indicator for the union of count-cutoff and
query failures.
-/

set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ} [NeZero m] {Seed : Type*} [MeasurableSpace Seed]

noncomputable def targetSignedError (P : Instance n) (lo z : ℝ)
    (E : Set ((((Fin n × Fin m) → ℝ) × Seed))) (v : (((Fin n × Fin m) → ℝ) × Seed)) : ℝ :=
  fixedReferenceRatioError P z v.1+3/((m:ℝ)*lo)+(if v∈E then 1 else 0)

lemma measurable_targetSignedError (P : Instance n) {lo z : ℝ} (hz : 0≤z)
    {E : Set ((((Fin n × Fin m) → ℝ) × Seed))} (hE : MeasurableSet E) :
    Measurable (targetSignedError P lo z E) :=
  (((measurable_fixedReferenceRatioError P hz).comp measurable_fst).add_const _).add
    (Measurable.ite hE measurable_const measurable_const)

omit [MeasurableSpace Seed] in
lemma targetSignedError_abs_le (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo z : ℝ} (hlo : 0<lo) (hz : lo≤z)
    (E : Set ((((Fin n × Fin m) → ℝ) × Seed))) (v : (((Fin n × Fin m) → ℝ) × Seed)) :
    |targetSignedError P lo z E v|≤2+3/((m:ℝ)*lo) := by
  have hd : (0:ℝ)≤3/((m:ℝ)*lo) := by positivity
  have hW := fixedReferenceRatioError_abs_le_one P hP (hlo.trans_le hz) v.1
  unfold targetSignedError
  apply (abs_add_le _ _).trans
  have hFlag : |(if v∈E then (1:ℝ) else 0)|≤1 := by split_ifs <;> norm_num
  have hWD := abs_add_le (fixedReferenceRatioError P z v.1) (3/((m:ℝ)*lo))
  rw [abs_of_nonneg hd] at hWD
  linarith

lemma integrable_targetSignedError_pow (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo z : ℝ} (hlo : 0<lo) (hz : lo≤z)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {E : Set ((((Fin n × Fin m) → ℝ) × Seed))}
    (hE : MeasurableSet E) (r : ℕ) :
    Integrable (fun v => targetSignedError P lo z E v^r) ((P.trainingCoordinateLaw m).prod ν) :=
  integrable_pow_of_bound (measurable_targetSignedError P (hlo.trans_le hz).le hE) (by positivity)
    (Filter.Eventually.of_forall (targetSignedError_abs_le P hP hlo hz E)) r

noncomputable def targetSignedErrorMeanConstant (lo hi : ℝ) : ℝ :=
  fixedReferenceRatioMeanConstant lo hi+3/lo+2

noncomputable def targetSignedErrorSecondMomentConstant (lo : ℝ) : ℝ :=57/lo^2+6

omit [MeasurableSpace Seed] in
lemma targetSignedError_dominates (P : Instance n)
    {lo z ρ : ℝ} (hlo : 0<lo) (hz : lo≤z)
    {E : Set ((((Fin n × Fin m) → ℝ) × Seed))} (v : (((Fin n × Fin m) → ℝ) × Seed))
    (hρ : ρ≤3/4)
    (hGood : v∉E → ρ≤(trainingInstance v.1).durationScalarRatio z+3/((m:ℝ)*lo)) :
    ρ-P.durationScalarRatio z≤targetSignedError P lo z E v := by
  unfold targetSignedError fixedReferenceRatioError
  by_cases hv : v∈E
  · rw [if_pos hv]
    have hR := (trainingInstance v.1).durationScalarRatio_bounds_of_pos (totalEmpiricalInstance_integrable _) (hlo.trans_le hz)
    have hC := optimalCompetitiveRatio_nonnegative
    have hd : (0:ℝ)≤3/((m:ℝ)*lo) := by positivity
    linarith
  · rw [if_neg hv]
    linarith [hGood hv]

lemma integral_add_event_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (d : ℝ) {E : Set Ω} (hE : MeasurableSet E) :
    (∫ v,f v+d+(if v∈E then (1:ℝ) else 0) ∂μ)=(∫ v,f v ∂μ)+d+μ.real E := by
  have hFlag : Integrable (fun v : Ω => if v∈E then (1:ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite hE measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun v => by split_ifs <;> norm_num))
  have hFlagMean : (∫ v : Ω,if v∈E then (1:ℝ) else 0 ∂μ)=μ.real E := by
    simpa only [Set.indicator_apply,Pi.one_apply] using integral_indicator_one (μ:=μ) hE
  rw [integral_add (f:=fun v => f v+d) (g:=fun v => if v∈E then 1 else 0)
    (hf.add (integrable_const d)) hFlag,
    integral_add (f:=f) (g:=fun _ => d) hf (integrable_const d),hFlagMean]
  simp only [integral_const,probReal_univ,one_smul]

/-- The mean of the signed target error under genuine training and fresh query seeds. -/
theorem targetSignedError_mean (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo hi z : ℝ}
    (hlo : 0<lo) (hlh : lo≤hi) (hz : z∈Icc lo hi)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {E : Set ((((Fin n × Fin m) → ℝ) × Seed))}
    (hE : MeasurableSet E) (hBad : ((P.trainingCoordinateLaw m).prod ν).real E≤1/(m:ℝ)+1/(m:ℝ)^2) :
    (∫ v,targetSignedError P lo z E v ∂(P.trainingCoordinateLaw m).prod ν)≤
      targetSignedErrorMeanConstant lo hi*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hWI : Integrable (fixedReferenceRatioError (m:=m) P z) (P.trainingCoordinateLaw m) := by
    simpa only [pow_one] using integrable_fixedReferenceRatioError_pow (m:=m) P hP (hlo.trans_le hz.1) 1
  have hp : MeasurePreserving (Prod.fst : (((Fin n × Fin m) → ℝ) × Seed) → ((Fin n × Fin m) → ℝ))
      ((P.trainingCoordinateLaw m).prod ν) (P.trainingCoordinateLaw m) := measurePreserving_fst
  have hWJ : Integrable (fun v : (((Fin n × Fin m) → ℝ) × Seed) => fixedReferenceRatioError P z v.1)
      ((P.trainingCoordinateLaw m).prod ν) := hp.integrable_comp_of_integrable hWI
  have hMap : (∫ v : (((Fin n × Fin m) → ℝ) × Seed),fixedReferenceRatioError P z v.1 ∂(P.trainingCoordinateLaw m).prod ν)=
      (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceRatioError P z a ∂P.trainingCoordinateLaw m) := by
    rw [integral_prod _ hWJ]
    simp only [integral_const,probReal_univ,one_smul]
  have hExact := integral_add_event_indicator ((P.trainingCoordinateLaw m).prod ν) hWJ (3/((m:ℝ)*lo)) hE
  change (∫ v,targetSignedError P lo z E v ∂(P.trainingCoordinateLaw m).prod ν)=
    (∫ v : (((Fin n × Fin m) → ℝ) × Seed),fixedReferenceRatioError P z v.1 ∂(P.trainingCoordinateLaw m).prod ν)+
      3/((m:ℝ)*lo)+((P.trainingCoordinateLaw m).prod ν).real E at hExact
  rw [hExact,hMap]
  have hm : (1:ℝ)≤m := by exact_mod_cast (NeZero.pos m)
  have hInv : 1/(m:ℝ)^2≤1/(m:ℝ) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hTail : 3/((m:ℝ)*lo)+((P.trainingCoordinateLaw m).prod ν).real E≤(3/lo+2)/(m:ℝ) := by
    have he : (3/lo+2)/(m:ℝ)=3/((m:ℝ)*lo)+2/(m:ℝ) := by ring
    rw [he]
    have hTwo : 1/(m:ℝ)+1/(m:ℝ)=2/(m:ℝ) := by ring
    have hp2 := hBad.trans (add_le_add (le_refl (1/(m:ℝ))) hInv)
    rw [hTwo] at hp2
    exact add_le_add (le_refl (3/((m:ℝ)*lo))) hp2
  have hMean := fixedReferenceRatioError_mean (m:=m) P hcap hlo hlh hz
  have hS := P.totalFirstMoment_nonnegative
  have hFactor : (3/lo+2)/(m:ℝ)≤((3/lo+2)*(1+P.totalFirstMoment*(1+P.totalFirstMoment)))/(m:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (show 0≤3/lo+2 by positivity) (mul_nonneg hS (by linarith : 0≤1+P.totalFirstMoment))]
  calc
    _ = (∫ a : (Fin n × Fin m) → ℝ,fixedReferenceRatioError P z a ∂P.trainingCoordinateLaw m)+
        (3/((m:ℝ)*lo)+((P.trainingCoordinateLaw m).prod ν).real E) := by ring
    _ ≤ fixedReferenceRatioMeanConstant lo hi*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ)+
        ((3/lo+2)*(1+P.totalFirstMoment*(1+P.totalFirstMoment)))/(m:ℝ) := add_le_add hMean (hTail.trans hFactor)
    _ = _ := by unfold targetSignedErrorMeanConstant; ring

end ProphetSecretary.Statistics.Calibration
