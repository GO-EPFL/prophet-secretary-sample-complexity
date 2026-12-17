import ProphetSecretary.Statistics.DiscreteSelectedRegret
import ProphetSecretary.Statistics.DiscreteFamilyDuration

/-!
# Scalar regret of the prepared numerical policy

The selected coefficient is fixed after offline preparation. Fresh
online query seeds couple its numerical policy to the exact capped
empirical-or-zero rule. The coupling costs at most four inverse samples
in scalar payoff, uniformly in the selected index.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} [NeZero n] [NeZero m] {TSeed PSeed : Type}
  [MeasurableSpace TSeed] [MeasurableSpace PSeed]

lemma frozenDiscreteFamily_scalarObjective_loss_le (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (hq : ∀ i l,0≤q i l) (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m lo < |estimate (calibratedReservoir q) A u z s-
        (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J)
    (j : Fin (J+1)) :
    let z := familyCoefficient lo (1/4) J j.val
    let y := calibratedReservoir q
    let N := policyQueryArrayLaw (n:=n) (J:=J) ν
    (RandomizedPolicy.ofRule N (canonicalCappedPolicy (totalEmpiricalInstance y) z)
      (canonicalCappedPolicy_isMeasurable _ (totalEmpiricalInstance_integrable _) (hlo.le.trans (familyCoefficient_range hlh J j.val).1))).scalarObjective P 1 z-
      (RandomizedPolicy.ofRule N (frozenDiscreteFamilyPolicy lo (1/4) estimate q j)
        (frozenDiscreteFamilyPolicy_isMeasurable lo (1/4) estimate he q j)).scalarObjective P 1 z≤4/(m:ℝ) := by
  let y := calibratedReservoir q
  let Q := totalEmpiricalInstance y
  let z := familyCoefficient lo (1/4) J j.val
  let N := policyQueryArrayLaw (n:=n) (J:=J) ν
  let π := frozenDiscreteFamilyPolicy lo (1/4) estimate q j
  let σ : Policy (PolicyQueryArray n J PSeed) n := canonicalCappedPolicy Q z
  have hz := familyCoefficient_range hlh J j.val
  have hz0 := hlo.le.trans hz.1
  have hπ := frozenDiscreteFamilyPolicy_isMeasurable lo (1/4) estimate he q j
  have hσ := canonicalCappedPolicy_isMeasurable (Seed:=PolicyQueryArray n J PSeed) Q (totalEmpiricalInstance_integrable y) hz0
  have hd := discreteFamily_actionDisagreement_le P ν hlo hlh (familyCoefficient_range hlh J)
    estimate he y (calibratedReservoir_nonnegative q hq) (calibratedReservoir_design_count q) hP hConf j
  change (P.worldLaw N).real {ω | π.actionDisagreement σ ω.2.2 ω.1 ω.2.1}≤3/(m:ℝ) at hd
  have h := RandomizedPolicy.ofRule_scalarObjective_sub_le_disagreement P hcap N π σ hπ hσ hz0
  apply h.trans
  calc
    _ ≤ (1+z)*(3/(m:ℝ)) := mul_le_mul_of_nonneg_left hd (by linarith only [hz0])
    _ = (3*(1+z))/(m:ℝ) := by ring
    _ ≤ 4/(m:ℝ) := div_le_div_of_nonneg_right (by dsimp [z]; linarith only [hz.2]) (Nat.cast_nonneg m)

omit [MeasurableSpace TSeed] in
lemma conditionalDiscretePolicy_scalarObjective_loss_le (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (νP : Measure PSeed) [IsProbabilityMeasure νP]
    {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (d : DiscreteOfflineData n m J TSeed PSeed)
    (hq : ∀ i l,0≤discreteOfflineEmpiricalBlock d i l) (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      νP.real {s | discretePolicyAccuracy m lo < |policyEstimate (calibratedReservoir (discreteOfflineEmpiricalBlock d)) A u z s-
        (totalEmpiricalInstance (calibratedReservoir (discreteOfflineEmpiricalBlock d))).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J) :
    let z := discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate d
    (conditionalDiscreteExactPolicy νP hlo.le hlh targetEstimate policyEstimate d).scalarObjective P 1 z-
      (conditionalDiscretePolicy νP lo (1/4) targetEstimate policyEstimate hC d).scalarObjective P 1 z≤4/(m:ℝ) :=
  frozenDiscreteFamily_scalarObjective_loss_le P hcap νP hlo hlh policyEstimate hC
    (discreteOfflineEmpiricalBlock d) hq hP hConf (discreteOfflinePrepare lo (1/4) targetEstimate policyEstimate d).2

/-- `eq:calibration-selected-regret` for the actual prepared numerical
policy; every selected coefficient may use both sample blocks. -/
theorem discreteOfflineNumerical_expected_regret_le (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hM : P.expectedMaximum≤1/64)
    (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ))
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hConf : ∀ q : Reservoir n m,(∀ i l,0≤q i l) → (∀ i l,q i l≤1) →
      ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
        νP.real {s | discretePolicyAccuracy m lo < |policyEstimate (calibratedReservoir q) A u z s-
          (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤discretePolicyFailureBound n m J) :
    (∫ d,discreteOfflineRegret P νP lo (1/4) targetEstimate policyEstimate hC d
      ∂discreteOfflineDataLaw (m:=m) (J:=J) P νT νP)≤
      (empiricalCandidateRegretConstant lo (1/4)+5)*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) := by
  let O := discreteOfflineDataLaw (m:=m) (J:=J) P νT νP
  have hP := P.integrable_maximum_of_bounded hcap
  have hNumI := integrable_discreteOfflineRegret (J:=J) P νT νP lo (1/4) targetEstimate policyEstimate hT hC hP hlo.le hlh
  have hExact := discreteOfflineExact_regret_control (J:=J) P hcap hM hm hCount νT νP hlo hlh targetEstimate policyEstimate hT hC
  have hFirst : MeasurePreserving (fun d : DiscreteOfflineData n m J TSeed PSeed => d.1.1) O (P.trainingCoordinateLaw m) :=
    measurePreserving_fst.comp measurePreserving_fst
  have hData : ∀ᵐ a ∂P.trainingCoordinateLaw m,∀ i l,0≤a (i,l) ∧ a (i,l)≤1 := by
    simp only [ae_all_iff]
    intro i l
    exact (measurePreserving_eval (fun q : Fin n × Fin m => P.law q.1) (i,l)).quasiMeasurePreserving.ae ((P.nonnegative i).and (hcap i))
  have hCountCut : P.positiveCount≤calibratedCountCutoff m := by
    have hLog : 0≤Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤m by omega))
    have hCut := calibratedCountCutoff_ge_four_log (show 1≤m by omega)
    linarith
  have hPoint : ∀ᵐ d ∂O,discreteOfflineRegret P νP lo (1/4) targetEstimate policyEstimate hC d≤
      (optimalScalarValue P 1 (discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate d)-
        (conditionalDiscreteExactPolicy νP hlo.le hlh targetEstimate policyEstimate d).scalarObjective P 1
          (discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate d))+4/(m:ℝ) := by
    filter_upwards [hFirst.quasiMeasurePreserving.ae hData] with d hd
    have hq0 : ∀ i l,0≤discreteOfflineEmpiricalBlock d i l := fun i l => (hd i l).1
    have hq1 : ∀ i l,discreteOfflineEmpiricalBlock d i l≤1 := fun i l => (hd i l).2
    have hLoss := conditionalDiscretePolicy_scalarObjective_loss_le P hcap νP hlo hlh targetEstimate policyEstimate hC d hq0 hCountCut (hConf _ hq0 hq1)
    unfold discreteOfflineRegret
    linarith only [hLoss]
  have h := integral_mono_ae hNumI (hExact.1.add (integrable_const (4/(m:ℝ)))) hPoint
  simp only [Pi.add_apply] at h
  rw [integral_add hExact.1 (integrable_const _),integral_const,probReal_univ,one_smul] at h
  have hBound := h.trans (add_le_add hExact.2 le_rfl)
  have hS := P.totalFirstMoment_nonnegative
  have hFactor : 1≤1+P.totalFirstMoment*(1+P.totalFirstMoment) := by
    nlinarith [mul_nonneg hS (by linarith : 0≤1+P.totalFirstMoment)]
  calc
    _ ≤ (empiricalCandidateRegretConstant lo (1/4)+1)*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ)+4/(m:ℝ) := hBound
    _ ≤ _ := by
      have hScale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor (by norm_num : (0:ℝ)≤4)) (Nat.cast_nonneg m)
      have hScale' : 4/(m:ℝ)≤4*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) := by simpa only [mul_one] using hScale
      calc
        _ ≤ (empiricalCandidateRegretConstant lo (1/4)+1)*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ)+
          4*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) := add_le_add le_rfl hScale'
        _ = _ := by ring

end ProphetSecretary.Statistics.Calibration
