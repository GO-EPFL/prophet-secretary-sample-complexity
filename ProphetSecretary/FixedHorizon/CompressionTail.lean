import ProphetSecretary.FixedHorizon.CompressionReach

/-! Integrating a tail at an independent uniform clock gives a bound by its mean. -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model
variable {n : ℕ}

private lemma uniform_tail_le {b : ℝ} (hb : 0 ≤ b) :
    Instance.uniformClock.real (Ici (1-b)) ≤ b := by
  by_cases h : b ≤ 1
  · rw [Instance.uniformClock_real_Ici (by linarith) (by linarith)]
    exact le_of_eq (by ring)
  · exact measureReal_le_one.trans (not_le.mp h).le

private lemma tail_clock_measure (k : Fin n) {z : ℝ} (hz : 0 < z)
    (x : ℝ) (hx : 0 ≤ x) :
    (Instance.clocksLaw n).real {u | z*(1-u k) ≤ x} ≤ x/z := by
  have heq : {u : Fin n → ℝ | z*(1-u k) ≤ x} = Function.eval k ⁻¹' Ici (1-x/z) := by
    ext u
    change z*(1-u k) ≤ x ↔ 1-x/z ≤ u k
    rw [sub_le_comm, le_div_iff₀ hz, mul_comm]
  rw [heq,Measure.real,Instance.clocksLaw,
    (measurePreserving_eval (fun _ : Fin n => Instance.uniformClock) k).measure_preimage
      measurableSet_Ici.nullMeasurableSet]
  exact uniform_tail_le (div_nonneg hx hz.le)

lemma integrable_eligibleTail (P : Instance n) (z : ℝ) (k : Fin n) :
    Integrable (eligibleTail P z k) (Instance.clocksLaw n) := by
  have hm : MeasurableSet {q : (Fin n → ℝ) × ℝ | z*(1-q.1 k) ≤ q.2} :=
    measurableSet_le (by fun_prop) measurable_snd
  have he : Measurable (eligibleTail P z k) :=
    (measurable_measure_prodMk_left (ν := P.law k) hm).ennreal_toReal
  apply Integrable.of_bound he.aestronglyMeasurable 1
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ eligibleTail P z k u from measureReal_nonneg)]
    exact measureReal_le_one

lemma integral_eligibleTail_le (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0 < z) (k : Fin n) :
    (∫ u, eligibleTail P z k u ∂Instance.clocksLaw n) ≤ marginalMeans P k / z := by
  let F : Set ((Fin n → ℝ) × ℝ) := {q | z*(1-q.1 k) ≤ q.2}
  have hm : MeasurableSet F := measurableSet_le (by fun_prop) measurable_snd
  let f := F.indicator (fun _ => (1:ℝ))
  have hi : Integrable f ((Instance.clocksLaw n).prod (P.law k)) :=
    (integrable_const (1:ℝ)).indicator hm
  have hright (u : Fin n → ℝ) : (∫ x, f (u,x) ∂P.law k) = eligibleTail P z k u := by
    have h := integral_indicator_const (μ := P.law k) (1:ℝ) (measurableSet_Ici (a := z*(1-u k)))
    rw [smul_eq_mul, mul_one] at h
    exact h
  have hleft (x : ℝ) : (∫ u, f (u,x) ∂Instance.clocksLaw n) =
      (Instance.clocksLaw n).real {u | z*(1-u k) ≤ x} := by
    have hm' : MeasurableSet {u : Fin n → ℝ | z*(1-u k) ≤ x} :=
      measurableSet_le (by fun_prop) measurable_const
    have h := integral_indicator_const (μ := Instance.clocksLaw n) (1:ℝ) hm'
    rw [smul_eq_mul, mul_one] at h
    exact h
  rw [← show (∫ q, f q ∂(Instance.clocksLaw n).prod (P.law k)) =
      ∫ u, eligibleTail P z k u ∂Instance.clocksLaw n by
        rw [integral_prod _ hi]
        exact integral_congr_ae (Eventually.of_forall hright),
    integral_prod_symm _ hi]
  change _ ≤ (∫ x, id x ∂P.law k) / z
  rw [← integral_div]
  apply integral_mono_ae hi.integral_prod_right ((P.integrable_maximum_iff.mp hP k).div_const z)
  filter_upwards [P.nonnegative k] with x hx
  rw [hleft]
  exact tail_clock_measure k hz x hx

end ProphetSecretary.FixedHorizon
