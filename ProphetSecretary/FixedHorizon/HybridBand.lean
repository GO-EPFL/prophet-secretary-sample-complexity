import ProphetSecretary.FixedHorizon.UpperTransfer
import ProphetSecretary.Model.RelativeValueBands
import ProphetSecretary.Statistics.CanonicalCandidateLoss

/-! # Cost of evaluating a displaced threshold at the original coefficient

Away from a relative band around the true continuation, the original
loss is at most twice the loss for the displaced objective. The width
of the exceptional band is proportional to the candidate's value.
-/
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n : ℕ} {Seed : Type} [MeasurableSpace Seed]

noncomputable def bandCost (P : Instance n) (z a : ℝ) (i : Fin n) (ω : World n Seed) :=
  if |ω.1 i - P.continuationAtArrival 1 z ω.1 ω.2.1 i| ≤ a * ω.1 i
    then a * ω.1 i else 0

lemma bandCost_int (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {z : ℝ} (hz : 0 < z) (a : ℝ) (i : Fin n) :
    Integrable (bandCost P z a i) (P.worldLaw ν : Measure (World n Seed)) := by
  have hv : Measurable (fun ω : World n Seed => P.continuationAtArrival 1 z ω.1 ω.2.1 i) :=
    P.measurable_continuationAtArrival hP zero_lt_one hz.le
      (fun j => by fun_prop) (fun j => by fun_prop) i
  have hx : Measurable (fun ω : World n Seed => ω.1 i) := by fun_prop
  have hm := measurableSet_le (continuous_abs.measurable.comp (hx.sub hv)) ((measurable_const (a := a)).mul hx)
  have hp : MeasurePreserving (fun ω : World n Seed => ω.1 i) (P.worldLaw ν) (P.law i) :=
    (measurePreserving_eval P.law i).comp measurePreserving_fst
  exact ((hp.integrable_comp_of_integrable (P.integrable_maximum_iff.mp hP i)).const_mul a).indicator hm

omit [MeasurableSpace Seed] in
lemma bandCost_clock (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (i : Fin n) (ω : World n Seed) (hx : 0 ≤ ω.1 i) :
    (∫ t, bandCost P z a i (Instance.replaceClock i (ω,t)) ∂Instance.uniformClock) ≤
      4*a^2*(2*P.totalFirstMoment+z)/z * ω.1 i := by
  let x := ω.1 i
  let g := P.candidateGap 1 z i x ω.2.1
  let D := {t | |g t| ≤ a*x}
  have hD : MeasurableSet D :=
    measurableSet_le (continuous_abs.measurable.comp (P.measurable_candidateGap hP zero_le_one hz.le i x ω.2.1)) measurable_const
  have he : (fun t => bandCost P z a i (Instance.replaceClock i (ω,t))) =
      D.indicator (fun _ => a*x) := by
    funext t
    simp only [bandCost, Instance.replaceClock, Set.indicator, D, g, x, Set.mem_setOf_eq,
      P.candidateGap_eq_replacedAcceptanceGap 1 z i ω.1 ω.2.1 t,one_mul]
  rw [he, integral_indicator_const _ hD, smul_eq_mul]
  change _ * (a * x) ≤ _ * x
  rcases hx.eq_or_lt with h|h
  · rw [show x = 0 from h.symm,mul_zero,mul_zero,mul_zero]
  have hx' : 0 < x := h
  have hS := P.totalFirstMoment_nonnegative
  have hm : Instance.uniformClock.real D ≤ 2*(a*x)/(z*1*x/(2*(2*1*P.totalFirstMoment+z))) := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [Instance.uniformClock, Measure.restrict_apply hD, inter_comm]
    exact P.candidateGap_relativeBand_volume hP zero_lt_one hz hx'
      (by linarith only [mul_le_mul_of_nonneg_right ha' hx'.le]) i ω.2.1
  apply (mul_le_mul_of_nonneg_right hm (mul_nonneg ha hx'.le)).trans_eq
  field_simp
  ring

lemma bandCost_le (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {z a : ℝ}
    (hz : 0 < z) (ha : 0 ≤ a) (ha' : a ≤ 1/2) (i : Fin n) :
    (∫ ω, bandCost P z a i ω ∂P.worldLaw ν) ≤
      4*a^2*(2*P.totalFirstMoment+z)/z * (∫ x, x ∂P.law i) := by
  let μ := P.worldLaw ν
  have hp : MeasurePreserving (fun ω : World n Seed => ω.1 i) μ (P.law i) :=
    (measurePreserving_eval P.law i).comp measurePreserving_fst
  have hR := P.replaceClock_measurePreserving ν i
  have hf := bandCost_int P hP ν hz a i
  have hI := hR.integrable_comp_of_integrable hf
  have he := hR.hasLaw.integral_comp hf.aestronglyMeasurable
  have hx := hp.hasLaw.integral_comp (measurable_id.aestronglyMeasurable (μ := P.law i))
  rw [← he, integral_prod _ hI, ← show (∫ ω : World n Seed, ω.1 i ∂μ) = ∫ x, x ∂P.law i from hx,
    ← integral_const_mul]
  apply integral_mono_ae hI.integral_prod_left
    ((hp.integrable_comp_of_integrable (P.integrable_maximum_iff.mp hP i)).const_mul _)
  filter_upwards [hp.quasiMeasurePreserving.ae (P.nonnegative i)] with ω hω
  exact bandCost_clock P hP hz ha ha' i ω hω

end ProphetSecretary.FixedHorizon
