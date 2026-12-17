import ProphetSecretary.Model.RelativeTiltLoss

/-!
# Dimension-free quadratic regret under a likelihood tilt

Paper correspondence: `upfish:curvature` and `upfish:linebound`. The base canonical
policy is held fixed and evaluated under the tilted independent online law.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators

namespace ProphetSecretary.Model

open ProphetSecretary.Probability

set_option maxHeartbeats 1200000

variable {n : ℕ}

lemma Instance.likelihoodWidePath_firstMoment_le (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
    (hm : ∀ i, ∫ x, h i x ∂P.law i = 0) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    (P.likelihoodWidePath h hh hb hm t).totalFirstMoment ≤ (5 / 4) * P.totalFirstMoment := by
  unfold Instance.totalFirstMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [P.likelihoodWidePath_of_mem h hh hb hm (ht.trans (by norm_num))]
  change (∫ x, x ∂tiltLaw (P.law i) (h i) t) ≤ _
  have hi := P.integrable_maximum_iff.mp hP i
  have hprod := hi.bdd_mul (hh i).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb i)
  have hmul : Integrable (fun x => tiltFactor (h i) t x * x) (P.law i) := by
    have heq : (fun x => tiltFactor (h i) t x * x) = (fun x => x + t * (h i x * x)) := by
      funext x; dsimp [tiltFactor]; ring
    rw [heq]
    exact hi.add (hprod.const_mul t)
  rw [integral_tiltLaw (hh i) ((hb i).mono (fun x hx =>
    (by norm_num : (0 : ℝ) ≤ 3 / 4).trans (tiltFactor_bounds ht hx).1))]
  calc
    _ ≤ ∫ x, (5 / 4 : ℝ) * x ∂P.law i := by
      apply integral_mono_ae hmul (hi.const_mul _)
      filter_upwards [hb i, P.nonnegative i] with x hx hx0
      exact mul_le_mul_of_nonneg_right (tiltFactor_bounds ht hx).2 hx0
    _ = _ := integral_const_mul _ _

/-- Explicit first-moment form, with no constant depending on the instance size. -/
theorem Instance.basePolicy_tilt_regret_le (P : Instance n)
    {H w c t : ℝ} (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
    (hw : 0 < w) (hc : 0 < c)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
    (hm : ∀ i, ∫ x, h i x ∂P.law i = 0) (ht : |t| ≤ 1 / 4) :
    let hP := P.integrable_maximum_of_bounded hbound
    let T := P.likelihoodWidePath h hh hb hm t
    0 ≤ optimalScalarValue T w c - (P.valuePolicy hP hw.le hc.le).scalarObjective T w c ∧
    optimalScalarValue T w c - (P.valuePolicy hP hw.le hc.le).scalarObjective T w c ≤
      (40 * w ^ 2 / c + 20 * w) * P.totalFirstMoment * (1 + P.totalFirstMoment) * t ^ 2 := by
  dsimp only
  let hP := P.integrable_maximum_of_bounded hbound
  let T := P.likelihoodWidePath h hh hb hm t
  let hT := T.integrable_maximum_of_bounded (P.likelihoodWidePath_bounded h hh hb hm t hbound)
  let π := P.valuePolicy hP hw.le hc.le
  let μ := T.worldLaw (Measure.dirac ())
  let K := 16 * w * (2 * w * P.totalFirstMoment + c) / c
  let F : Fin n → World n Unit → ℝ := fun i ω =>
    π.rule.arrivalBellmanLoss T w c () ω.1 ω.2.1 i
  have hK : 0 ≤ K := by have hS := P.totalFirstMoment_nonnegative; dsimp [K]; positivity
  have hFI (i : Fin n) : Integrable (F i) μ :=
    π.rule.integrable_arrivalBellmanLoss π.measurable_rule T hT (Measure.dirac ()) hw hc.le i
  have hmean (i : Fin n) : (∫ ω, F i ω ∂μ) ≤ K * t ^ 2 * ∫ x, x ∂T.law i := by
    have hp : MeasurePreserving (fun ω : World n Unit => ω.1 i) μ (T.law i) :=
      (measurePreserving_eval T.law i).comp measurePreserving_fst
    have hxi := hp.integrable_comp_of_integrable (T.integrable_maximum_iff.mp hT i)
    have hclock := T.replaceClock_measurePreserving (Measure.dirac ()) i
    have hprod := hclock.integrable_comp_of_integrable (hFI i)
    have hmF : Measurable (F i) := π.rule.measurable_arrivalBellmanLoss π.measurable_rule T hT hw hc.le
      measurable_const (fun j => (measurable_pi_apply j).comp measurable_fst)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) i
    have heq := integral_map (μ := μ.prod Instance.uniformClock) hclock.measurable.aemeasurable hmF.aestronglyMeasurable
    rw [hclock.map_eq] at heq
    have hinner : ∀ᵐ ω : World n Unit ∂μ,
        (∫ s, F i (Instance.replaceClock i (ω, s)) ∂Instance.uniformClock) ≤ K * t ^ 2 * ω.1 i := by
      filter_upwards [hp.quasiMeasurePreserving.ae (T.nonnegative i)] with ω hx
      exact P.basePolicy_tilt_localLoss_clock_bound hbound hw hc h hh hb hm ht ω.1 ω.2.1 i hx
    have hi := integral_mono_ae hprod.integral_prod_left (hxi.const_mul (K * t ^ 2)) hinner
    have hfub := integral_prod (fun z : World n Unit × ℝ => F i (Instance.replaceClock i z)) hprod
    calc
      _ = ∫ ω, ∫ s, F i (Instance.replaceClock i (ω, s)) ∂Instance.uniformClock ∂μ := heq.trans hfub
      _ ≤ ∫ ω : World n Unit, K * t ^ 2 * ω.1 i ∂μ := hi
      _ = K * t ^ 2 * ∫ x, x ∂T.law i := by
        rw [integral_const_mul (K * t ^ 2)]
        congr 1
        have hmap := integral_map (μ := μ) hp.measurable.aemeasurable
          (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
        rw [hp.map_eq] at hmap
        exact hmap.symm
  refine ⟨sub_nonneg.mpr (scalarObjective_le_optimal π T hT hw.le hc.le), ?_⟩
  have hreg := π.scalarRegret_le_sum_arrivalLoss T hT hw hc.le
  have hsum : (∑ i, ∫ ω, F i ω ∂μ) ≤ K * t ^ 2 * T.totalFirstMoment := by
    apply (Finset.sum_le_sum (fun i _ => hmean i)).trans_eq
    simp only [Instance.totalFirstMoment, Finset.mul_sum]
  have hS := P.totalFirstMoment_nonnegative
  have htilt := P.likelihoodWidePath_firstMoment_le hP h hh hb hm ht
  have hupper := hreg.trans (hsum.trans (mul_le_mul_of_nonneg_left htilt (mul_nonneg hK (sq_nonneg t))))
  have hc0 : c ≠ 0 := hc.ne'
  have heq : K * t ^ 2 * ((5 / 4) * P.totalFirstMoment) =
      (40 * w ^ 2 / c * P.totalFirstMoment ^ 2 + 20 * w * P.totalFirstMoment) * t ^ 2 := by
    dsimp [K]
    field_simp
    ring
  rw [heq] at hupper
  apply hupper.trans
  have hpos : 0 ≤ 40 * w ^ 2 / c := by positivity
  nlinarith [mul_nonneg (mul_nonneg hpos hS) (sq_nonneg t),
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 20 * w) (sq_nonneg P.totalFirstMoment)) (sq_nonneg t)]

/-- The constant is fixed before instance size and laws, uniformly on positive
coefficient ranges. The cap is needed only to supply integrability. -/
theorem likelihoodTilt_curvature_uniform {W δ : ℝ} (hW : 0 < W) (hδ : 0 < δ) :
    0 < 40 * W ^ 2 / δ + 20 * W ∧
    ∀ {n : ℕ} (P : Instance n) {H w c t : ℝ}
      (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
      (hw : 0 < w) (_hwW : w ≤ W) (_hδc : δ ≤ c)
      (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
      (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
      (hm : ∀ i, ∫ x, h i x ∂P.law i = 0) (_ht : |t| ≤ 1 / 4),
      let hP := P.integrable_maximum_of_bounded hbound
      let T := P.likelihoodWidePath h hh hb hm t
      0 ≤ optimalScalarValue T w c - (P.valuePolicy hP hw.le (hδ.trans_le _hδc).le).scalarObjective T w c ∧
      optimalScalarValue T w c - (P.valuePolicy hP hw.le (hδ.trans_le _hδc).le).scalarObjective T w c ≤
        (40 * W ^ 2 / δ + 20 * W) * P.totalFirstMoment * (1 + P.totalFirstMoment) * t ^ 2 := by
  refine ⟨by positivity, ?_⟩
  intro n P H w c t hbound hw hwW hδc h hh hb hm ht
  have hc := hδ.trans_le hδc
  have hp := P.basePolicy_tilt_regret_le hbound hw hc h hh hb hm ht
  refine ⟨hp.1, hp.2.trans ?_⟩
  have hnum : 40 * w ^ 2 ≤ 40 * W ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hwW 2) (by norm_num)
  have hdiv : 40 * w ^ 2 / c ≤ 40 * W ^ 2 / δ :=
    div_le_div₀ (by positivity) hnum hδ hδc
  have hcoef : 40 * w ^ 2 / c + 20 * w ≤ 40 * W ^ 2 / δ + 20 * W := by nlinarith
  have hS := P.totalFirstMoment_nonnegative
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hS) (by linarith)) (sq_nonneg t)

end ProphetSecretary.Model
