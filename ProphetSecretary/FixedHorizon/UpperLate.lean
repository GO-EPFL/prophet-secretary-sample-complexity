import ProphetSecretary.FixedHorizon.UpperEarly
import ProphetSecretary.FixedHorizon.UpperForced

/-!
# Excluding early decisions in the common-clock coupling

The first possible disagreement, if early, belongs to the union of the
candidate crossing bands. The rest of the duration difference is exactly
the late response on the lower policy's surviving trajectories.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def fullRule (P : Instance n) (z : ℝ) : Policy Unit n :=
  thresholdPolicy (fun _ A u i => P.valueThreshold 1 z A u i)

def lateDifference (P : Instance n) (z d t : ℝ) (ω : World n Unit) : ℝ :=
  if t < stop (fullRule P (z-d)) ω then
    stop (fullRule P (z+d)) ω - stop (fullRule P (z-d)) ω else 0

lemma fullDecision (P : Instance n) (z : ℝ) (ω : World n Unit) (i : Fin n) :
    (fullRule P z).action ω.2.2 Finset.univ ω.1 ω.2.1 i = true ↔
      P.continuationAtArrival 1 z ω.1 ω.2.1 i ≤ ω.1 i := by
  rw [P.continuationAtArrival_eq_threshold zero_lt_one z, one_mul]
  simp only [Policy.action, fullRule, thresholdPolicy, decide_eq_true_eq]

lemma early_stop_in_union (P : Instance n) {z d t : ℝ} (ω : World n Unit)
    (hl : stop (fullRule P (z-d)) ω ≤ t)
    (hstrict : stop (fullRule P (z-d)) ω < stop (fullRule P (z+d)) ω) :
    ω ∈ crossingUnion P z d t := by
  let lo := fullRule P (z-d)
  let hi := fullRule P (z+d)
  have hm : stop lo ω ∈ lo.stopTimes ω.2.2 Finset.univ ω.1 ω.2.1 :=
    Finset.min'_mem _ ⟨1,Finset.mem_insert_self _ _⟩
  rcases Finset.mem_insert.mp hm with hbad | hm
  · have h1 : stop hi ω ≤ 1 := hi.stoppingTime_le_one _ _ _ _
    exact False.elim (not_lt_of_ge (h1.trans_eq hbad.symm) hstrict)
  obtain ⟨i,hi',hti⟩ := Finset.mem_image.mp hm
  have hlo' := ((lo.mem_accepted _ _ _ _ _).mp hi').2
  have hnot : ¬ hi.action ω.2.2 Finset.univ ω.1 ω.2.1 i = true := by
    intro h
    have hstop := hi.stoppingTime_le_of_accepted _ _ _ _ _
      ((hi.mem_accepted _ _ _ _ _).mpr ⟨Finset.mem_univ i,h⟩)
    exact not_lt_of_ge (hstop.trans_eq hti) hstrict
  exact Set.mem_iUnion.mpr ⟨i, hti.trans_le hl, (fullDecision P _ ω i).mp hlo',
    lt_of_not_ge (mt (fullDecision P _ ω i).mpr hnot)⟩

lemma lateDifference_integrable (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z d : ℝ}
    (hd : 0 ≤ d) (hzd : d ≤ z) (t : ℝ) :
    Integrable (lateDifference P z d t) (P.worldLaw (Measure.dirac ())) := by
  have hl := P.valueThreshold_policy_isMeasurable hP zero_le_one (sub_nonneg.mpr hzd)
  have hu := P.valueThreshold_policy_isMeasurable hP zero_le_one (add_nonneg (hd.trans hzd) hd)
  let lo := fullRule P (z-d)
  let hi := fullRule P (z+d)
  exact ((P.integrable_worldTime (Measure.dirac ()) hi hu Finset.univ).sub
    (P.integrable_worldTime (Measure.dirac ()) lo hl Finset.univ)).indicator
      (measurableSet_lt measurable_const (lo.measurable_worldTime hl Finset.univ))

theorem lateDifference_lower (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z d : ℝ}
    (hd : 0 ≤ d) (hzd : d < z) (t : ℝ) :
    let μ := P.worldLaw (Measure.dirac ())
    let hi := P.valuePolicy hP zero_le_one (add_nonneg (hd.trans hzd.le) hd)
    let lo := P.valuePolicy hP zero_le_one (sub_nonneg.mpr hzd.le)
    hi.expectedDuration P - lo.expectedDuration P - μ.real (crossingUnion P z d t) ≤
      ∫ ω, lateDifference P z d t ω ∂μ := by
  let μ := P.worldLaw (Measure.dirac ())
  let hi := P.valuePolicy hP zero_le_one (add_nonneg (hd.trans hzd.le) hd)
  let lo := P.valuePolicy hP zero_le_one (sub_nonneg.mpr hzd.le)
  let E := crossingUnion P z d t
  have he := crossingUnion_measurable P hP hd hzd t
  have hE : Integrable (E.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator he
  have hhi : Integrable (stop (fullRule P (z+d))) μ := hi.integrable_realizedDuration P
  have hlo : Integrable (stop (fullRule P (z-d))) μ := lo.integrable_realizedDuration P
  have hlate := lateDifference_integrable P hP hd hzd.le t
  have hineq := integral_mono_ae ((hhi.sub hlo).sub hE) hlate (by
    filter_upwards [P.worldTime_mem_unitInterval (Measure.dirac ()) (fullRule P (z-d))
      Finset.univ] with ω hω
    have hu : stop (fullRule P (z+d)) ω ≤ 1 := Policy.stoppingTime_le_one _ _ _ _ _
    have hl : 0 ≤ stop (fullRule P (z-d)) ω := hω.1
    simp only [Pi.sub_apply, lateDifference]
    have hnon : 0 ≤ E.indicator (fun _ => (1:ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    split_ifs with h
    · exact sub_le_self _ hnon
    · by_cases hstrict : stop (fullRule P (z-d)) ω < stop (fullRule P (z+d)) ω
      · rw [Set.indicator_of_mem (show ω ∈ E from early_stop_in_union P ω (not_lt.mp h) hstrict)]
        linarith only [hl,hu]
      · linarith only [hnon,hstrict])
  rw [integral_sub' (hhi.sub hlo) hE, integral_sub' hhi hlo, integral_indicator_const 1 he,
    smul_eq_mul, mul_one] at hineq
  exact hineq

end

end ProphetSecretary.FixedHorizon
