import ProphetSecretary.Statistics.DiscreteFamilyCoupling
import ProphetSecretary.Statistics.DiscreteCalibratedLearner
import ProphetSecretary.Statistics.CalibratedCoefficientGrid
import ProphetSecretary.Reach.CanonicalCappedDuration

/-!
# Mean duration of the frozen discrete family

The validation profiles have the actual online duration means. Adjacent
numerical means are compared through the exact capped design family.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} {PSeed : Type}

noncomputable def frozenDiscreteFamilyPolicy (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m) (j : Fin (J+1)) :
    Policy (PolicyQueryArray n J PSeed) n :=
  (discreteFamilyPolicy lo hi estimate j).pullbackSeed (fun r => (q,r))

lemma frozenDiscreteFamilyPolicy_eq_capped (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m) (j : Fin (J+1)) :
    frozenDiscreteFamilyPolicy lo hi estimate q j=
      cappedHistoryThresholdPolicy (fun r => familyThreshold lo hi estimate j (calibratedReservoir q,r)) := rfl

variable [MeasurableSpace PSeed]

lemma frozenDiscreteFamilyPolicy_isMeasurable (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (j : Fin (J+1)) : (frozenDiscreteFamilyPolicy lo hi estimate q j).IsMeasurable :=
  Policy.pullbackSeed_measurable _ (discreteFamilyPolicy_isMeasurable lo hi estimate he j)
    (measurable_const.prodMk measurable_id)

omit [MeasurableSpace PSeed] in
lemma discreteValidationTimes_eq_actual (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m)
    (ω : World n (PolicyQueryArray n J PSeed)) (j : Fin (J+1))
    (hu : ∀ i,ω.2.1 i∈Icc (0:ℝ) 1) :
    discreteValidationTimes lo hi estimate q ω j=
      (frozenDiscreteFamilyPolicy lo hi estimate q j).stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 := by
  have hClock : (fun i => unitRemaining (1-ω.2.1 i))=ω.2.1 := by
    funext i
    rw [unitRemaining_eq (show 1-ω.2.1 i∈Icc (0:ℝ) 1 by constructor <;> linarith only [(hu i).1,(hu i).2])]
    ring
  dsimp only [discreteValidationTimes]
  rw [hClock]
  rfl

lemma discreteValidationTimes_mean_eq (P : Instance n) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m) (j : Fin (J+1)) :
    (∫ ω : World n (PolicyQueryArray n J PSeed),discreteValidationTimes lo hi estimate q ω j
      ∂P.worldLaw (policyQueryArrayLaw ν))=
      (frozenDiscreteFamilyPolicy lo hi estimate q j).meanDuration P (policyQueryArrayLaw ν) := by
  apply integral_congr_ae
  filter_upwards [P.world_clocks_mem_unitInterval (policyQueryArrayLaw ν)] with ω hu
  exact discreteValidationTimes_eq_actual lo hi estimate q ω j hu

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} [NeZero n] [NeZero m] {PSeed : Type} [MeasurableSpace PSeed]

omit [NeZero n] [NeZero m] in
lemma calibratedReservoir_nonnegative (q : Reservoir n m) (hq : ∀ i l,0≤q i l) :
    ∀ i l,0≤calibratedReservoir q i l := by
  unfold calibratedReservoir
  split_ifs
  · exact hq
  · exact fun _ _ => le_rfl

omit [NeZero n] in
lemma calibratedReservoir_design_count (q : Reservoir n m) :
    (totalEmpiricalInstance (calibratedReservoir q)).positiveCount≤calibratedCountCutoff m := by
  simpa only [empiricalPositiveCount_eq,trainingInstance,MeasurableEquiv.symm_apply_apply] using
    calibratedReservoir_positiveCount q

/-- The numerical mean stays within the proved action-coupling error of
its fixed canonical cap-accepting design policy. -/
theorem discreteFamily_meanDuration_error (P : Instance n) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    {lo : ℝ} (hlo : 0<lo) (hord : lo≤1/4)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (hq : ∀ i l,0≤q i l) (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m lo < |estimate (calibratedReservoir q) A u z s-
        (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤
        discretePolicyFailureBound n m J) (j : Fin (J+1)) :
    |(frozenDiscreteFamilyPolicy lo (1/4) estimate q j).meanDuration P (policyQueryArrayLaw ν)-
      (canonicalCappedPolicy (totalEmpiricalInstance (calibratedReservoir q))
        (familyCoefficient lo (1/4) J j.val)).meanDuration P (policyQueryArrayLaw (n:=n) (J:=J) ν)|≤3/(m:ℝ) := by
  let y := calibratedReservoir q
  let Q := totalEmpiricalInstance y
  let π := frozenDiscreteFamilyPolicy lo (1/4) estimate q j
  let σ : Policy (PolicyQueryArray n J PSeed) n := canonicalCappedPolicy Q (familyCoefficient lo (1/4) J j.val)
  let νa := policyQueryArrayLaw (n:=n) (J:=J) ν
  have hπ : π.IsMeasurable := frozenDiscreteFamilyPolicy_isMeasurable lo (1/4) estimate he q j
  have hσ : σ.IsMeasurable := canonicalCappedPolicy_isMeasurable Q (totalEmpiricalInstance_integrable y)
    (hlo.le.trans (familyCoefficient_range hord J j.val).1)
  have hd := discreteFamily_actionDisagreement_le P ν hlo hord (familyCoefficient_range hord J)
    estimate he y (calibratedReservoir_nonnegative q hq) (calibratedReservoir_design_count q) hP hConf j
  change (P.worldLaw νa).real {ω | π.actionDisagreement σ ω.2.2 ω.1 ω.2.1}≤3/(m:ℝ) at hd
  have h₁ := π.meanDuration_sub_le_disagreement σ hπ hσ P νa
  have h₂ := σ.meanDuration_sub_le_disagreement π hσ hπ P νa
  have hSymm : {ω : World n (PolicyQueryArray n J PSeed) | σ.actionDisagreement π ω.2.2 ω.1 ω.2.1}=
      {ω | π.actionDisagreement σ ω.2.2 ω.1 ω.2.1} := by
    ext ω
    simp only [Policy.actionDisagreement,ne_comm]
  rw [hSymm] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂,hd],h₁.trans hd⟩

/-- Adjacent numerical duration means have a dimension-free mesh bound. -/
theorem discreteFamily_adjacent_meanDuration (P : Instance n) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    {lo : ℝ} (hlo : 0<lo) (hord : lo≤1/4) (hJ : 0<J)
    (hSize : (m:ℝ)*(1/4-lo)≤(J:ℝ))
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (hq : ∀ i l,0≤q i l) (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m lo < |estimate (calibratedReservoir q) A u z s-
        (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤
        discretePolicyFailureBound n m J) (j : Fin J) :
    (frozenDiscreteFamilyPolicy lo (1/4) estimate q j.succ).meanDuration P (policyQueryArrayLaw ν)-
      (frozenDiscreteFamilyPolicy lo (1/4) estimate q j.castSucc).meanDuration P (policyQueryArrayLaw ν)≤
      (1/lo+6)/(m:ℝ) := by
  let Q := totalEmpiricalInstance (calibratedReservoir q)
  let νa := policyQueryArrayLaw (n:=n) (J:=J) ν
  let a := familyCoefficient lo (1/4) J j.val
  let b := familyCoefficient lo (1/4) J (j.val+1)
  have ha : lo≤a := (familyCoefficient_range hord J j.val).1
  have hab : a≤b := familyCoefficient_monotone hord J (Nat.le_succ _)
  have hb : lo≤b := ha.trans hab
  have hStep : b-a≤1/(m:ℝ) := familyCoefficient_mesh (NeZero.pos m) hJ hSize j.isLt
  have hExact := (canonicalCappedPolicy_meanDuration_increment Q P (totalEmpiricalInstance_integrable _) νa
    (hlo.trans_le ha) hab).2
  have hFraction : 1-a/b≤1/(lo*(m:ℝ)) := by
    have hb0 : 0<b := hlo.trans_le hb
    have he : 1-a/b=(b-a)/b := by field_simp
    rw [he]
    apply le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hlo hb)
    have h := div_le_div_of_nonneg_right hStep hlo.le
    have hEq : (1/(m:ℝ))/lo=1/(lo*(m:ℝ)) := by ring
    exact h.trans_eq hEq
  have h₁ := discreteFamily_meanDuration_error P ν hlo hord estimate he q hq hP hConf j.succ
  have h₂ := discreteFamily_meanDuration_error P ν hlo hord estimate he q hq hP hConf j.castSucc
  obtain ⟨_,h₁⟩ := abs_le.mp h₁
  obtain ⟨h₂,_⟩ := abs_le.mp h₂
  change (canonicalCappedPolicy Q b : Policy (PolicyQueryArray n J PSeed) n).meanDuration P νa-
    (canonicalCappedPolicy Q a).meanDuration P νa≤1-a/b at hExact
  change (frozenDiscreteFamilyPolicy lo (1/4) estimate q j.succ).meanDuration P νa-
    (canonicalCappedPolicy Q b).meanDuration P νa≤3/(m:ℝ) at h₁
  change -(3/(m:ℝ))≤(frozenDiscreteFamilyPolicy lo (1/4) estimate q j.castSucc).meanDuration P νa-
    (canonicalCappedPolicy Q a).meanDuration P νa at h₂
  have hEq : 1/(lo*(m:ℝ))+6/(m:ℝ)=(1/lo+6)/(m:ℝ) := by ring
  change (frozenDiscreteFamilyPolicy lo (1/4) estimate q j.succ).meanDuration P νa-
    (frozenDiscreteFamilyPolicy lo (1/4) estimate q j.castSucc).meanDuration P νa≤(1/lo+6)/(m:ℝ)
  rw [← hEq]
  simp only [div_eq_mul_inv] at h₁ h₂ hExact hFraction ⊢
  linarith only [h₁,h₂,hExact,hFraction]

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} {PSeed : Type}

lemma frozenDiscreteFamilyPolicy_reward_ge_floor {lo hi : ℝ} (hlo : 0≤lo) (hord : lo≤hi)
    (hhi : hi≤1) (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m)
    (j : Fin (J+1)) (r : PolicyQueryArray n J PSeed) (x u : Fin n → ℝ)
    (hx : ∀ i,0≤x i) (hu : ∀ i,u i∈Icc (0:ℝ) 1) :
    familyCoefficient lo hi J j.val *
      (1-(frozenDiscreteFamilyPolicy lo hi estimate q j).stoppingTime r Finset.univ x u)≤
      (frozenDiscreteFamilyPolicy lo hi estimate q j).reward r Finset.univ x u := by
  have hz := familyCoefficient_range hord J j.val
  rw [frozenDiscreteFamilyPolicy_eq_capped]
  apply cappedHistoryThresholdPolicy_reward_ge_duration_floor _ r x u
    (hlo.trans hz.1) (hz.2.trans hhi) hx hu
  intro i
  rw [← unitRemaining_eq (hu i)]
  exact ProphetSecretary.Statistics.durationFloor_le_nestedContinuation
    (familyCoefficient lo hi J)
    (familyQuery lo hi estimate (calibratedReservoir q,r) (u i) i (history Finset.univ x u (u i)))
    (unitRemaining (u i)) j.val

variable [MeasurableSpace PSeed]

/-- The actual last numerical policy leaves mean duration at least `15/16`
on the bounded class used by calibration. -/
theorem discreteFamily_last_reportedMean_ge (P : Instance n) (νP : Measure PSeed)
    [IsProbabilityMeasure νP] (hP : Integrable Instance.maximum P.valuesLaw)
    (hM : P.expectedMaximum≤1/64) {lo : ℝ} (hlo : 0≤lo) (hord : lo≤1/4) (hJ : 0<J)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) (q : Reservoir n m) :
    15/16≤∫ ω : World n (PolicyQueryArray n J PSeed),
      discreteValidationTimes lo (1/4) estimate q ω (Fin.last J) ∂P.worldLaw (policyQueryArrayLaw νP) := by
  let ν := policyQueryArrayLaw (n:=n) (J:=J) νP
  let π := frozenDiscreteFamilyPolicy lo (1/4) estimate q (Fin.last J)
  let R := RandomizedPolicy.ofRule ν π (frozenDiscreteFamilyPolicy_isMeasurable lo (1/4) estimate he q _)
  have hVal : MeasurePreserving (fun ω : World n (PolicyQueryArray n J PSeed) => ω.1)
      (P.worldLaw ν) P.valuesLaw := measurePreserving_fst
  have hAe : ∀ᵐ ω ∂P.worldLaw ν,(1/4:ℝ)*(1-R.realizedDuration ω)≤R.realizedReward ω := by
    filter_upwards [P.world_clocks_mem_unitInterval ν,hVal.quasiMeasurePreserving.ae P.ae_nonnegative] with ω hu hx
    have h := frozenDiscreteFamilyPolicy_reward_ge_floor hlo hord (by norm_num : (1/4:ℝ)≤1)
      estimate q (Fin.last J) ω.2.2 ω.1 ω.2.1 hx hu
    rw [Fin.val_last,familyCoefficient_last lo _ hJ] at h
    exact h
  have hInt := integral_mono_ae (((integrable_const (1:ℝ)).sub (R.integrable_realizedDuration P)).const_mul (1/4))
    (R.integrable_realizedReward P hP) hAe
  change (∫ ω,(1/4:ℝ)*(1-R.realizedDuration ω) ∂P.worldLaw R.seedLaw)≤R.expectedReward P at hInt
  rw [integral_const_mul,integral_sub (f:=fun _ => (1:ℝ)) (g:=R.realizedDuration)
    (integrable_const (1:ℝ)) (R.integrable_realizedDuration P),integral_const,probReal_univ,one_smul] at hInt
  have hR := (R.expectedReward_le_maximum P hP).trans hM
  rw [discreteValidationTimes_mean_eq P νP lo (1/4) estimate q (Fin.last J)]
  change 15/16≤R.expectedDuration P
  change (1/4:ℝ)*(1-R.expectedDuration P)≤R.expectedReward P at hInt
  nlinarith only [hInt,hR]

end ProphetSecretary.Statistics.Calibration
