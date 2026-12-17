import ProphetSecretary.Statistics.CalibratedClockRounding
import ProphetSecretary.Statistics.DiscretePolicyFamily
import ProphetSecretary.Statistics.CalibratedPolicyCoupling

/-! # Absorbing reported clocks into the policy-query contract -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

variable {n m J : ℕ} {PSeed : Type} [MeasurableSpace PSeed] [NeZero m]

lemma clockRoundedEstimate_confidence_margin (ν : Measure PSeed) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) {δ h a p : ℝ} (ha : 0≤a)
    (hf : ∀ t∈Icc (0:ℝ) 1,f t∈Icc (0:ℝ) t ∧ t-f t≤δ)
    (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m) (A : Finset (Fin n))
    {u z : ℝ} (hu : u∈Icc (0:ℝ) 1) (hz : 0≤z) (hBudget : a+z*δ≤h)
    (hConf : ∀ v∈Icc (0:ℝ) 1,ν.real {r | a < |estimate q A v z r-
      (totalEmpiricalInstance q).continuationValue A v 1 z|}≤p) :
    ν.real {r | h < |clockRoundedEstimate f estimate q A u z r-
      (totalEmpiricalInstance q).continuationValue A u 1 z|}≤p := by
  let t := 1-u
  let v := unitRemaining (f t)
  let Q := totalEmpiricalInstance q
  have ht : t∈Icc (0:ℝ) 1 := ⟨by dsimp only [t]; linarith [hu.2],by dsimp only [t]; linarith [hu.1]⟩
  have hft : f t∈Icc (0:ℝ) 1 := ⟨(hf t ht).1.1,(hf t ht).1.2.trans ht.2⟩
  have hv := unitRemaining_range (f t)
  have hDiff : v-u=t-f t := by dsimp only [v]; rw [unitRemaining_eq hft]; dsimp only [t]; ring
  have hDiff0 : 0≤v-u := hDiff ▸ sub_nonneg.mpr (hf t ht).1.2
  have hDiff1 : v-u≤δ := hDiff ▸ (hf t ht).2
  have hQ := totalEmpiricalInstance_integrable q
  have hV := optimalScalarValue_horizon_lipschitz (Q.restrictTo A) (Q.restrictTo_integrable_maximum A hQ)
    (w := 1) zero_le_one hz hv.1 hu.1
  rw [abs_of_nonneg hDiff0] at hV
  have hTime : |Q.continuationValue A v 1 z-Q.continuationValue A u 1 z|≤z*δ :=
    hV.trans (mul_le_mul_of_nonneg_left hDiff1 hz)
  have hFloor := Q.durationWeight_le_continuationValue hQ A hu.1 zero_le_one hz
  have hInc : {r | h < |clockRoundedEstimate f estimate q A u z r-Q.continuationValue A u 1 z|}⊆
      {r | a < |estimate q A v z r-Q.continuationValue A v 1 z|} := by
    intro r hr
    change a < |estimate q A v z r-Q.continuationValue A v 1 z|
    change h < |clockRoundedEstimate f estimate q A u z r-Q.continuationValue A u 1 z| at hr
    apply lt_of_not_ge
    intro hGood
    have hBound := clockRoundedEstimate_error hz ha hDiff1 hFloor hTime hGood
    have hOut : |clockRoundedEstimate f estimate q A u z r-Q.continuationValue A u 1 z|≤h :=
      hBound.trans hBudget
    exact not_lt_of_ge hOut hr
  exact (measureReal_mono hInc).trans (hConf v hv)

noncomputable def discreteClockEstimate (f : ℝ → ℝ) (estimate : ContinuationEstimator n m PSeed) :
    ContinuationEstimator n m PSeed :=
  fun q A u z r => if z≤1/4 then clockRoundedEstimate f estimate q A u z r else estimate q A u z r

omit [NeZero m] in
lemma measurable_discreteClockEstimate {f : ℝ → ℝ} (hf : Measurable f)
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun q : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    Measurable (fun q : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      discreteClockEstimate f estimate q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (measurable_clockRoundedEstimate hf estimate he) he

lemma discreteClockEstimate_confidence (ν : Measure PSeed) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) {δ h p : ℝ} (hδ : 0≤δ) (hh : 0<h) (hm : 2≤m)
    (hf : ∀ t∈Icc (0:ℝ) 1,f t∈Icc (0:ℝ) t ∧ t-f t≤δ) (hMesh : δ≤h/(m:ℝ))
    (estimate : ContinuationEstimator n m PSeed) (q : Reservoir n m) (A : Finset (Fin n))
    {u z : ℝ} (hu : u∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 4)
    (hConf : ∀ v∈Icc (0:ℝ) 1,ν.real {r | 5*h/6 < |estimate q A v z r-
      (totalEmpiricalInstance q).continuationValue A v 1 z|}≤p) :
    ν.real {r | h < |discreteClockEstimate f estimate q A u z r-
      (totalEmpiricalInstance q).continuationValue A u 1 z|}≤p := by
  by_cases hSmall : z≤1/4
  · have hmR : (2:ℝ)≤m := by exact_mod_cast hm
    have hStep : h/(m:ℝ)≤h/2 := div_le_div_of_nonneg_left hh.le (by norm_num) hmR
    have hBudget : 5*h/6+z*δ≤h := by
      have hZ := mul_le_mul_of_nonneg_right hSmall hδ
      linarith only [hMesh,hStep,hZ,hh]
    simpa only [discreteClockEstimate,if_pos hSmall] using
      clockRoundedEstimate_confidence_margin ν f (by positivity) hf estimate q A hu hz.1 hBudget hConf
  · have hInc : {r | h < |discreteClockEstimate f estimate q A u z r-
        (totalEmpiricalInstance q).continuationValue A u 1 z|}⊆
        {r | 5*h/6 < |estimate q A u z r-(totalEmpiricalInstance q).continuationValue A u 1 z|} := by
      intro r hr
      simp only [discreteClockEstimate,if_neg hSmall] at hr
      change h < |estimate q A u z r-(totalEmpiricalInstance q).continuationValue A u 1 z| at hr
      change 5*h/6 < |estimate q A u z r-(totalEmpiricalInstance q).continuationValue A u 1 z|
      linarith only [hr,hh]
    exact (measureReal_mono hInc).trans (hConf u hu)

omit [NeZero m] [MeasurableSpace PSeed] in
lemma familyThreshold_discreteClockEstimate {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi) (hhi : hi≤1/4)
    (f : ℝ → ℝ) (estimate : ContinuationEstimator n m PSeed)
    (j : Fin (J+1)) (p : Reservoir n m × PolicyQueryArray n J PSeed)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hf : f t∈Icc (0:ℝ) t) (i : Fin n) (H : History n) :
    familyThreshold lo hi (discreteClockEstimate f estimate) j p t i H=
      familyThreshold lo hi estimate j p (f t) i (annotateClockHistory f H) := by
  have hQuery : familyQuery lo hi (discreteClockEstimate f estimate) p t i H=
      familyQuery lo hi (clockRoundedEstimate f estimate) p t i H := by
    funext k
    unfold familyQuery discreteClockEstimate
    rw [if_pos ((familyCoefficient_range hlh J k).2.trans hhi)]
  have hSame : familyThreshold lo hi (discreteClockEstimate f estimate) j p t i H=
      familyThreshold lo hi (clockRoundedEstimate f estimate) j p t i H := by
    unfold familyThreshold
    rw [hQuery]
  exact hSame.trans (familyThreshold_clockRounded hlo hlh f estimate j p ht hf i H)

omit [NeZero m] [MeasurableSpace PSeed] in
lemma discreteFamilyPolicy_clockRounded {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi) (hhi : hi≤1/4)
    (f : ℝ → ℝ) (estimate : ContinuationEstimator n m PSeed)
    (j : Fin (J+1)) (p : Reservoir n m × PolicyQueryArray n J PSeed)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hf : f t∈Icc (0:ℝ) t) (i : Fin n) (x : ℝ) (H : History n) :
    (discreteFamilyPolicy lo hi (discreteClockEstimate f estimate) j).decide p t i x H=
      ((discreteFamilyPolicy lo hi estimate j).withClockAnnotations f).decide p t i x H := by
  simp only [discreteFamilyPolicy,Policy.withClockAnnotations,cappedHistoryThresholdPolicy,
    familyThreshold_discreteClockEstimate hlo hlh hhi f estimate j (calibratedReservoir p.1,p.2) ht hf i H]

end ProphetSecretary.Statistics.Calibration
