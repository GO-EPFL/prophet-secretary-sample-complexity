import ProphetSecretary.Statistics.DiscreteConditioning
import ProphetSecretary.Statistics.CalibratedCoefficientGrid
import ProphetSecretary.Model.FrozenSelectedGapIntegrability

/-!
# Statistics of the prepared discrete policy

The selected coefficient depends on the first block, target queries,
and validation profiles. Its reward, duration, scalar regret and scalar
gap are measurable integrable functions of precisely that offline data.
-/

set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]

noncomputable def discreteOfflineCoefficient (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) : ℝ :=
  familyCoefficient lo hi J (discreteOfflinePrepare lo hi targetEstimate policyEstimate d).2.val

lemma measurable_discreteOfflineCoefficient (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Measurable (discreteOfflineCoefficient (J:=J) lo hi targetEstimate policyEstimate) :=
  (measurable_of_countable (fun j : Fin (J+1) => familyCoefficient lo hi J j.val)).comp
    (measurable_snd.comp (measurable_discreteOfflinePrepare lo hi targetEstimate policyEstimate hT hC))

omit [MeasurableSpace TSeed] [MeasurableSpace PSeed] in
lemma discreteOfflineCoefficient_range {lo hi : ℝ} (hlh : lo≤hi)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) :
    discreteOfflineCoefficient lo hi targetEstimate policyEstimate d∈Icc lo hi := familyCoefficient_range hlh _ _

section Statistics
variable (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
  [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
  (lo hi : ℝ) (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
  (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
local notation "D" => DiscreteOfflineData n m J TSeed PSeed
local notation "S" => PolicyQueryArray n J PSeed
local notation "O" => discreteOfflineDataLaw (m:=m) (J:=J) P νT νP
local notation "N" => policyQueryArrayLaw (n:=n) (J:=J) νP
local notation "C" => conditionalDiscretePolicy (J:=J) νP lo hi targetEstimate policyEstimate hC
local notation "Q" => discreteOfflineOnlinePolicy (J:=J) P νT νP lo hi targetEstimate policyEstimate hT hC
local notation "Z" => discreteOfflineCoefficient (J:=J) lo hi targetEstimate policyEstimate

private lemma conditioned_outcomes (p : D × World n S) :
    (Q).realizedReward (mergeDiscreteWorld p)=(C p.1).realizedReward p.2 ∧
    (Q).realizedDuration (mergeDiscreteWorld p)=(C p.1).realizedDuration p.2 := by
  apply Policy.outcomes_eq_of_actions_eq
  intro i
  rfl

include νT hT in
lemma measurable_conditionalDiscreteReward : Measurable (fun d : D => (C d).expectedReward P) := by
  have hM := mergeDiscreteWorld_measurePreserving (m:=m) (J:=J) P νT νP
  have hf := (Q).measurable_realizedReward.comp hM.measurable
  have hm := (hf.stronglyMeasurable.integral_prod_right' (ν:=P.worldLaw N)).measurable
  convert hm using 1
  funext d
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => (conditioned_outcomes P νT νP lo hi targetEstimate policyEstimate hT hC (d,ω)).1.symm)

include νT hT in
lemma measurable_conditionalDiscreteDuration : Measurable (fun d : D => (C d).expectedDuration P) := by
  have hM := mergeDiscreteWorld_measurePreserving (m:=m) (J:=J) P νT νP
  have hf := (Q).measurable_realizedDuration.comp hM.measurable
  have hm := (hf.stronglyMeasurable.integral_prod_right' (ν:=P.worldLaw N)).measurable
  convert hm using 1
  funext d
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => (conditioned_outcomes P νT νP lo hi targetEstimate policyEstimate hT hC (d,ω)).2.symm)

include νT hT in
lemma measurable_conditionalDiscreteScalarObjective (hP : Integrable Instance.maximum P.valuesLaw) :
    Measurable (fun d : D => (C d).scalarObjective P 1 (Z d)) := by
  have hZ := measurable_discreteOfflineCoefficient (J:=J) lo hi targetEstimate policyEstimate hT hC
  have h := (measurable_conditionalDiscreteReward (J:=J) P νT νP lo hi targetEstimate policyEstimate hT hC).add
    (hZ.mul (measurable_conditionalDiscreteDuration (J:=J) P νT νP lo hi targetEstimate policyEstimate hT hC))
  convert h using 1
  funext d
  simpa only [one_mul,Pi.add_apply,Pi.mul_apply] using (C d).scalarObjective_eq P hP 1 (Z d)

noncomputable def discreteOfflineRegret (d : D) : ℝ := optimalScalarValue P 1 (Z d)-(C d).scalarObjective P 1 (Z d)

include hT in
lemma integrable_discreteOfflineRegret (hP : Integrable Instance.maximum P.valuesLaw)
    (hlo : 0≤lo) (hlh : lo≤hi) : Integrable (discreteOfflineRegret P νP lo hi targetEstimate policyEstimate hC) O := by
  have hZ := measurable_discreteOfflineCoefficient (J:=J) lo hi targetEstimate policyEstimate hT hC
  have hz (d : D) : 0≤Z d := hlo.trans (discreteOfflineCoefficient_range hlh targetEstimate policyEstimate d).1
  have hV := P.measurable_scalarValue_coefficients hP measurable_const hZ (fun _ => zero_le_one) hz
  have hJ := measurable_conditionalDiscreteScalarObjective (J:=J) P νT νP lo hi targetEstimate policyEstimate hT hC hP
  apply Integrable.of_bound (hV.sub hJ).aestronglyMeasurable (P.expectedMaximum+max 0 hi)
  exact Filter.Eventually.of_forall fun d => by
    have h0 := sub_nonneg.mpr (scalarObjective_le_optimal (C d) P hP zero_le_one (hz d))
    have hJ0 := (C d).scalarObjective_nonnegative P hP zero_le_one (hz d)
    have hV1 := optimalScalarValue_le_benchmark P hP zero_le_one (hz d)
    have hZ1 := (discreteOfflineCoefficient_range hlh targetEstimate policyEstimate d).2
    simp only [Real.norm_eq_abs,Pi.sub_apply]
    rw [abs_of_nonneg h0]
    simp only [one_mul] at hV1
    nlinarith [le_max_right (0:ℝ) hi]

include hT hC in
lemma integrable_discreteOfflineGap (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (hlo : 0≤lo) (hlh : lo≤hi) :
    Integrable (fun d : D => normalizedScalarGap P (1/(1+Z d))) O := by
  have hZ := measurable_discreteOfflineCoefficient (J:=J) lo hi targetEstimate policyEstimate hT hC
  apply P.integrable_normalizedGap_of_weight hcap O (measurable_const.div (measurable_const.add hZ))
  intro d
  have hz : 0≤Z d := hlo.trans (discreteOfflineCoefficient_range hlh targetEstimate policyEstimate d).1
  have hd : (0:ℝ)<1+Z d := by linarith only [hz]
  exact ⟨div_nonneg zero_le_one hd.le,(div_le_one hd).mpr (by linarith only [hz])⟩

end Statistics
end ProphetSecretary.Statistics.Calibration
