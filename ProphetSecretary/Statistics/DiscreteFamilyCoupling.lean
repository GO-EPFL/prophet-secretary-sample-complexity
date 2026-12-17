import ProphetSecretary.Statistics.DiscretePolicyFamily
import ProphetSecretary.Statistics.CalibratedPolicyQueries
import ProphetSecretary.Reach.CappedThresholdComparison

/-!
# Accuracy and reach for the discrete numerical family

The exact capped design policy supplies deletion monotonicity. The
numerical family is compared to it on a common online execution, using
fresh conditional query confidence and the deterministic design-count
cutoff. The constant is uniform in the selected coefficient.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
noncomputable def discretePolicyFailureBound (n m J : ℕ) : ℝ :=
  1/((m:ℝ)^2*(n:ℝ)*(J+1))

lemma discretePolicyBoundaryLoss_le {m : ℕ} [NeZero m] {zlo z LQ LP L : ℝ}
    (hzlo : 0 < zlo) (hz : zlo ≤ z) (hQ0 : 0 ≤ LQ) (hQ : LQ ≤ L)
    (hP : LP ≤ L) :
    (2*(zlo/((m : ℝ)*(1+L)^2))/(z/(1+LQ)))*LP ≤ 2/(m : ℝ) := by
  have hL : 0 ≤ L := hQ0.trans hQ
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hzp : 0 < z := hzlo.trans_le hz
  let a := zlo/z
  let b := (1+LQ)/(1+L)
  let c := LP/(1+L)
  have ha0 : 0 ≤ a := div_nonneg hzlo.le hzp.le
  have ha1 : a ≤ 1 := (div_le_one hzp).mpr hz
  have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have hb1 : b ≤ 1 := (div_le_one (by linarith : 0 < 1+L)).mpr (by linarith)
  have hc1 : c ≤ 1 := (div_le_one (by linarith : 0 < 1+L)).mpr (by linarith)
  calc
    _ = (2/(m : ℝ))*a*b*c := by
      dsimp [a,b,c]
      have hd : 1+L ≠ 0 := by positivity
      have he : 1+LQ ≠ 0 := by positivity
      field_simp
    _ ≤ (2/(m : ℝ))*a*b := mul_le_of_le_one_right (by positivity) hc1
    _ ≤ (2/(m : ℝ))*a := mul_le_of_le_one_right (by positivity) hb1
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ha1

variable {n m J : ℕ} [NeZero n] [NeZero m] {PSeed : Type} [MeasurableSpace PSeed]

lemma discretePolicyFailureBound_mul_slots :
    (n:ℝ)*(J+1)*discretePolicyFailureBound n m J=1/(m:ℝ)^2 := by
  have hn : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hJ : (J:ℝ)+1≠0 := by positivity
  unfold discretePolicyFailureBound
  field_simp

noncomputable def discretePolicyAccuracy (m : ℕ) (lo : ℝ) : ℝ :=
  lo/((m:ℝ)*(1+calibratedCountCutoff m)^2)

/-- `lem:calibration-coupling` on the underlying continuous clocks.
The exact cutoff is the one used by the new empirical-or-zero input. -/
theorem discreteFamily_actionDisagreement_le (P : Instance n) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    {lo : ℝ} (hlo : 0<lo) (hord : lo≤1/4)
    (hz : ∀ l,familyCoefficient lo (1/4) J l∈Icc lo (1/4:ℝ))
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (y : Reservoir n m) (hy : ∀ i l,0≤y i l)
    (hQ : (totalEmpiricalInstance y).positiveCount≤calibratedCountCutoff m)
    (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m lo < |estimate y A u z s-(totalEmpiricalInstance y).continuationValue A u 1 z|}≤
        discretePolicyFailureBound n m J) (j : Fin (J+1)) :
    let θ : PolicyQueryArray n J PSeed → ℝ → Fin n → History n → ℝ :=
      fun r => familyThreshold lo (1/4) estimate j (y,r)
    (P.worldLaw (policyQueryArrayLaw (n := n) (J := J) ν)).real {ω |
      (cappedHistoryThresholdPolicy θ).actionDisagreement
        (canonicalCappedPolicy (totalEmpiricalInstance y) (familyCoefficient lo (1/4) J j.val))
        ω.2.2 ω.1 ω.2.1}≤3/(m:ℝ) := by
  let Q := totalEmpiricalInstance y
  let z := familyCoefficient lo (1/4) J j.val
  let νa := policyQueryArrayLaw (n := n) (J := J) ν
  let θ : PolicyQueryArray n J PSeed → ℝ → Fin n → History n → ℝ :=
    fun r => familyThreshold lo (1/4) estimate j (y,r)
  have hh : 0≤discretePolicyAccuracy m lo := by
    unfold discretePolicyAccuracy
    positivity
  have hEvent := familyThresholdError_probability_le P ν hord estimate he y hy hh
    (fun l => ⟨hlo.le.trans (hz l).1,(hz l).2.trans (by norm_num)⟩) hConf j
  rw [discretePolicyFailureBound_mul_slots] at hEvent
  have hd := cappedThreshold_actionDisagreement_probability Q P (totalEmpiricalInstance_integrable y)
    νa θ (hlo.trans_le (hz j.val).1) hh
  have hBoundary := discretePolicyBoundaryLoss_le (m := m) hlo (hz j.val).1 (Q.tailCount_nonnegative 0) hQ hP
  have hm1 : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
  have hmR : 0<(m:ℝ) := by linarith only [hm1]
  have hInv : 1/(m:ℝ)^2≤1/(m:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hmR (by nlinarith only [hm1])
  change (P.worldLaw νa).real {ω | (cappedHistoryThresholdPolicy θ).actionDisagreement
    (canonicalCappedPolicy Q z) ω.2.2 ω.1 ω.2.1}≤_
  apply hd.trans
  change (P.worldLaw νa).real {ω | ∃ i,discretePolicyAccuracy m lo<
    |familyThreshold lo (1/4) estimate j (y,ω.2.2) (ω.2.1 i) i
      (history Finset.univ ω.1 ω.2.1 (ω.2.1 i))-Q.continuationAtArrival 1 z ω.1 ω.2.1 i|}+
    (2*discretePolicyAccuracy m lo/(z/(1+Q.positiveCount)))*P.positiveCount≤_
  have hBoundary' : (2*discretePolicyAccuracy m lo/(z/(1+Q.positiveCount)))*P.positiveCount≤2/(m:ℝ) := hBoundary
  have hSum := add_le_add (hEvent.trans hInv) hBoundary'
  exact hSum.trans_eq (by ring)

/-- `eq:calibration-reach-transfer`, for each fixed member of the
numerical family. Fresh online randomness permits later coefficient selection. -/
theorem discreteFamily_duration_le_reach (P : Instance n) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    {lo : ℝ} (hlo : 0<lo) (hord : lo≤1/4)
    (hz : ∀ l,familyCoefficient lo (1/4) J l∈Icc lo (1/4:ℝ))
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (y : Reservoir n m) (hy : ∀ i l,0≤y i l)
    (hQ : (totalEmpiricalInstance y).positiveCount≤calibratedCountCutoff m)
    (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m lo < |estimate y A u z s-(totalEmpiricalInstance y).continuationValue A u 1 z|}≤
        discretePolicyFailureBound n m J) (j : Fin (J+1)) (i : Fin n) :
    let θ : PolicyQueryArray n J PSeed → ℝ → Fin n → History n → ℝ :=
      fun r => familyThreshold lo (1/4) estimate j (y,r)
    let π := cappedHistoryThresholdPolicy θ
    let νa := policyQueryArrayLaw (n := n) (J := J) ν
    π.meanDuration P νa≤π.reachProbability P νa i+6/(m:ℝ) := by
  let θ : PolicyQueryArray n J PSeed → ℝ → Fin n → History n → ℝ :=
    fun r => familyThreshold lo (1/4) estimate j (y,r)
  let π := cappedHistoryThresholdPolicy θ
  let σ : Policy (PolicyQueryArray n J PSeed) n :=
    canonicalCappedPolicy (totalEmpiricalInstance y) (familyCoefficient lo (1/4) J j.val)
  let νa := policyQueryArrayLaw (n := n) (J := J) ν
  have hπ : π.IsMeasurable := cappedHistoryThresholdPolicy_isMeasurable θ
    (measurable_familyThreshold lo (1/4) estimate he j (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop))
  have hσ : σ.IsMeasurable := canonicalCappedPolicy_isMeasurable _ (totalEmpiricalInstance_integrable y)
    (hlo.le.trans (hz j.val).1)
  have hd := discreteFamily_actionDisagreement_le P ν hlo hord hz estimate he y hy hQ hP hConf j
  have hT := π.meanDuration_sub_le_disagreement σ hπ hσ P νa
  have hReach := π.reachProbability_reverse_le_disagreement σ P νa i
  have hExact := canonicalCappedPolicy_meanDuration_le_reach (totalEmpiricalInstance y) P
    (totalEmpiricalInstance_integrable y) νa (hlo.le.trans (hz j.val).1) i
  change (P.worldLaw νa).real {ω | π.actionDisagreement σ ω.2.2 ω.1 ω.2.1}≤3/(m:ℝ) at hd
  change σ.meanDuration P νa≤σ.reachProbability P νa i at hExact
  change π.meanDuration P νa≤π.reachProbability P νa i+_
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hT,hReach,hExact,hd]

end ProphetSecretary.Statistics.Calibration
