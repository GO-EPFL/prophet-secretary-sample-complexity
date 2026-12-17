import ProphetSecretary.FixedHorizon.UpperStability
import ProphetSecretary.Model.ContinuationCoefficientMeasurability

/-!
# Integrating the empirical timing errors under an adaptive choice of weight

A selector may depend jointly on the sample reservoir and on independent
side information, including all validation profiles.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n k : ℕ} [NeZero k] {Seed : Type} [MeasurableSpace Seed]

def fitError (P : Instance n) (Z : Reservoir n k × Seed → ℝ)
    (p : Reservoir n k × Seed) : ℝ :=
  timeError P (totalEmpiricalInstance p.1) (Z p)

lemma fitted_regret_eq (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    (p : Reservoir n k × Seed) (hz : 0 ≤ Z p) :
    let L := Learner.empiricalWithSelectedWeights Seed ν (fun _ => 1) Z measurable_const hZ
    designRegret P (totalEmpiricalInstance p.1) (Z p) =
      optimalScalarValue P 1 (Z p) -
        (L.frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p) := by
  let L := Learner.empiricalWithSelectedWeights Seed ν (fun _ => 1) Z measurable_const hZ
  have hdec : (L.frozenRule p.1 p.2).decide =
      (fullRule (totalEmpiricalInstance p.1) (Z p)).decide := by
    funext u t i x H
    cases u
    exact Learner.empiricalWithSelectedWeights_decide Seed ν (fun _ => 1) Z
      measurable_const hZ p.1 p.2 zero_lt_one hz t i x H
  have heq : L.frozenRule p.1 p.2 = fullRule (totalEmpiricalInstance p.1) (Z p) :=
    congrArg Policy.mk hdec
  change _ = optimalScalarValue P 1 (Z p) -
    ∫ ω : World n Unit, 1 * (L.frozenRule p.1 p.2).reward ω.2.2 Finset.univ ω.1 ω.2.1 +
      Z p * (L.frozenRule p.1 p.2).stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1
      ∂P.worldLaw (Measure.dirac ())
  rw [heq]
  rfl

lemma fitError_measurable (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z) (hz : ∀ p, 0 ≤ Z p) :
    Measurable (fitError P Z) := by
  let A := Reservoir n k × Seed
  let T := A × World n Unit
  let truePolicy : Policy A n := thresholdPolicy (fun p B t j => P.valueThreshold 1 (Z p) B t j)
  have htrue : truePolicy.IsMeasurable := by
    let Ω := A × (ℝ × Fin n × ℝ × History n)
    have hB : Measurable (fun w : Ω => unseen w.2.2.2.2) := measurable_unseen.comp (by fun_prop)
    have ht : Measurable (fun w : Ω => w.2.1) := by fun_prop
    have hi : Measurable (fun w : Ω => w.2.2.1) := by fun_prop
    have hx : Measurable (fun w : Ω => w.2.2.2.1) := by fun_prop
    have hm := P.measurable_valueThreshold_coefficients hP
      (w := fun _ => 1) measurable_const (hZ.comp measurable_fst) ht hB hi
      (fun _ => zero_lt_one) (fun w => hz w.1)
    apply measurable_to_bool
    change MeasurableSet {w : Ω | truePolicy.decide w.1 w.2.1 w.2.2.1 w.2.2.2.1
      w.2.2.2.2 = true}
    simp only [truePolicy, thresholdPolicy, decide_eq_true_eq]
    exact measurableSet_le hm hx
  let fitPolicy := empiricalSelectedPolicy (fun _ => 1) Z
  have hfit := empiricalSelectedPolicy_isMeasurable (W := fun _ => 1) measurable_const hZ
  have hx (i : Fin n) : Measurable (fun z : T => z.2.1 i) := by fun_prop
  have hu (i : Fin n) : Measurable (fun z : T => z.2.2.1 i) := by fun_prop
  have h1 := fitPolicy.measurable_stoppingTime hfit (measurable_fst : Measurable
    (fun z : T => z.1)) hx hu Finset.univ
  have h2 := truePolicy.measurable_stoppingTime htrue (measurable_fst : Measurable
    (fun z : T => z.1)) hx hu Finset.univ
  have h3 := continuous_abs.measurable.comp (h1.sub h2)
  have hmap := (h3.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw (Measure.dirac ()))).measurable
  convert hmap using 1
  funext p
  have hdec : (fun t i x H => fitPolicy.decide p t i x H) =
      (fun t i x H => (fullRule (totalEmpiricalInstance p.1) (Z p)).decide () t i x H) := by
    funext t i x H
    exact empiricalCanonicalPolicy_decide p.1 zero_lt_one (hz p) t i x H
  have he (ω : World n Unit) : fitPolicy.stoppingTime p Finset.univ ω.1 ω.2.1 =
      stop (fullRule (totalEmpiricalInstance p.1) (Z p)) ω := by
    have hacc : fitPolicy.accepted p Finset.univ ω.1 ω.2.1 =
        (fullRule (totalEmpiricalInstance p.1) (Z p)).accepted () Finset.univ ω.1 ω.2.1 := by
      ext i
      simp only [Policy.mem_accepted, Policy.action, congrFun (congrFun (congrFun
        (congrFun hdec (ω.2.1 i)) i) (ω.1 i)) (history Finset.univ ω.1 ω.2.1 (ω.2.1 i))]
    change _ = (fullRule (totalEmpiricalInstance p.1) (Z p)).stoppingTime () Finset.univ ω.1 ω.2.1
    unfold Policy.stoppingTime Policy.stopTimes
    simp only [hacc]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [Function.comp_apply,Pi.sub_apply,he]
  rfl

lemma timeError_le_one (P Q : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {z : ℝ} (hz : 0 ≤ z) :
    timeError P Q z ≤ 1 := by
  have hI : Integrable (fun ω =>
      |stop (fullRule Q z) ω - stop (fullRule P z) ω|) (P.worldLaw (Measure.dirac ())) :=
    ((P.integrable_worldTime _ _ (Q.valueThreshold_policy_isMeasurable hQ zero_le_one hz)
      Finset.univ).sub (P.integrable_worldTime _ _
      (P.valueThreshold_policy_isMeasurable hP zero_le_one hz) Finset.univ)).abs
  have h := integral_mono_ae hI (integrable_const (1:ℝ)) (by
    filter_upwards [P.worldTime_mem_unitInterval (Measure.dirac ()) (fullRule Q z) Finset.univ,
      P.worldTime_mem_unitInterval (Measure.dirac ()) (fullRule P z) Finset.univ] with ω h1 h2
    change stop _ _ ∈ Icc (0:ℝ) 1 at h1 h2
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2], by linarith [h1.2,h2.1]⟩)
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

theorem selected_empirical_time_error (P : Instance n) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hRange : ∀ p, Z p ∈ Icc lo hi) :
    let μ := (P.reservoirLaw k).prod ν
    Integrable (fitError P Z) μ ∧
      (∫ p, fitError P Z p ∂μ) ≤ Real.sqrt ((8/lo) *
        (empiricalCandidateRegretConstant lo hi * P.totalFirstMoment *
          (1+P.totalFirstMoment)/(k:ℝ))) := by
  letI : IsProbabilityMeasure (P.reservoirLaw k) := P.reservoirLaw_probability k
  let D := (P.reservoirLaw k).prod ν
  let L := Learner.empiricalWithSelectedWeights Seed ν (fun _ => 1) Z measurable_const hZ
  let R := fun p : Reservoir n k × Seed =>
    optimalScalarValue P 1 (Z p) - (L.frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)
  have hP := P.integrable_maximum_of_bounded hcap
  have hz (p) := hlo.trans_le (hRange p).1
  have hRI : Integrable R D :=
    L.integrable_selectedRegret P hP hZ (fun p => (hz p).le) (Eventually.of_forall fun p => (hRange p).2)
  have hm := fitError_measurable P hP hZ fun p => (hz p).le
  have hb : ∀ᵐ p ∂D, |fitError P Z p| ≤ 1 := by
    filter_upwards [] with p
    have hnn : 0 ≤ fitError P Z p := integral_nonneg (fun _ => abs_nonneg _)
    rw [abs_of_nonneg hnn]
    exact timeError_le_one P _ hP (totalEmpiricalInstance_integrable p.1) (hz p).le
  have hI : Integrable (fitError P Z) D := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    simpa only [Real.norm_eq_abs] using hb
  have hI2 := Probability.integrable_pow_of_bound hm zero_le_one hb 2
  have hpoint (p : Reservoir n k × Seed) :
      (fitError P Z p)^2 ≤ (8/lo)*R p := by
    have hr : 0 ≤ R p :=
      sub_nonneg.mpr (scalarObjective_le_optimal _ P hP zero_le_one (hz p).le)
    have he := timeError_bound P _ hP (totalEmpiricalInstance_integrable p.1) (hz p)
    rw [fitted_regret_eq P ν hZ p (hz p).le] at he
    have hnn : 0 ≤ fitError P Z p := integral_nonneg (fun _ => abs_nonneg _)
    have hpos : 0 ≤ 8*R p/Z p := div_nonneg (by positivity) (hz p).le
    have hsq := (Real.le_sqrt hnn hpos).mp he
    rw [div_mul_eq_mul_div]
    exact hsq.trans (div_le_div_of_nonneg_left (by positivity) hlo (hRange p).1)
  have hs := Reach.sq_integral_le_integral_sq D hI hI2
  have hle := integral_mono hI2 (hRI.const_mul (8/lo)) hpoint
  rw [integral_const_mul] at hle
  have hr := Learner.empiricalSelectedScalar_expected_regret_le P hcap ν hZ hlo hlh hRange
  exact ⟨hI, Real.le_sqrt_of_sq_le (hs.trans (hle.trans
    (mul_le_mul_of_nonneg_left hr (by positivity))))⟩

end

end ProphetSecretary.FixedHorizon
