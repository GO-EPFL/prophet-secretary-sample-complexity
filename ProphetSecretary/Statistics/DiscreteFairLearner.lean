import ProphetSecretary.Statistics.DiscreteFairParameters

/-!
# Statistical guarantee for finite-bit scalar planning

Only the policy callback absorbs rounded clocks. The target callback is
unchanged. All confidence premises are discharged by finite fair-bit queries.
-/

set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

noncomputable def fairDiscreteLearnerCore (n m J : ℕ) [NeZero n] [NeZero m]
    (lo : ℝ) (hlo : 0<lo) (hlh : lo≤1/4) (hJ : 0<J) (hm : 2≤m)
    (f : ℝ → ℝ) (hf : Measurable f) : Learner n (2*m) :=
  let hT := inverseSampleAccuracy_mem m hm
  let hpT := discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ
  let hP := discretePolicyAccuracy_mem m (NeZero.pos m) hlo hlh
  let hpP := discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ
  discreteLearnerCore (J:=J) lo (1/4)
    (discreteFairSeedLaw n m (1/(m:ℝ)) (discreteTargetFailureBudget m J) hT hpT)
    (discreteFairSeedLaw n m (discretePolicyAccuracy m lo) (discretePolicyFailureBound n m J) hP hpP)
    (discreteFairTargetCall _ _ hT hpT)
    (discreteClockEstimate f (publicCalibrationKeyFairCall _ _ hP hpP))
    (measurable_discreteFairTargetCall _ _ hT hpT)
    (measurable_discreteClockEstimate hf _ (measurable_publicCalibrationKeyFairCall _ _ hP hpP))

/-- The finite-bit planner gives the same uniform bounded statistical rate
as the independent real-key planner, before validation records are rounded. -/
theorem fairDiscreteLearnerCore_bounded (μ μ₀ : ℝ) (hμ₀ : 0<μ₀) (hμ₀μ : μ₀≤μ) (hμHi : μ<1/64) :
    ∃ K : ℝ,0<K ∧ ∀ (n m J : ℕ) [NeZero n] [NeZero m],
      let lo := discreteLowerCoefficient μ₀
      ∀ (hJ : 0<J) (hm : 2≤m), (m:ℝ)*(1/4-lo)≤J →
      ∀ (f : ℝ → ℝ) (hf : Measurable f) (δ : ℝ),0≤δ →
        (∀ t∈Icc (0:ℝ) 1,f t∈Icc (0:ℝ) t ∧ t-f t≤δ) → δ≤discretePolicyAccuracy m lo/(m:ℝ) →
      ∀ P : Instance n,(∀ i,∀ᵐ x ∂P.law i,x≤1) → μ≤P.expectedMaximum → P.expectedMaximum≤1/64 →
        P.positiveCount≤2*Real.log (m:ℝ) →
        let L := fairDiscreteLearnerCore n m J lo (discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)).1
          (discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)).2.le hJ hm f hf
        optimalCompetitiveRatio*P.expectedMaximum-K/(m:ℝ)≤L.expectedReward P ∧
          ∀ i : Fin n,optimalCompetitiveRatio-K/(m:ℝ)≤L.reachProbability P i := by
  obtain ⟨K,hK,hMain⟩ := exists_discrete_bounded_constant μ μ₀ hμ₀ hμ₀μ hμHi
  refine ⟨K,hK,?_⟩
  intro n m J hn hmI
  dsimp only
  intro hJ hm hSize f hf δ hδ hRound hMesh P hcap hMean hM hCount
  let lo := discreteLowerCoefficient μ₀
  have hz := discreteLowerCoefficient_bounds hμ₀ (hμ₀μ.trans hμHi.le)
  let hT := inverseSampleAccuracy_mem m hm
  let hpT := discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ
  let hP := discretePolicyAccuracy_mem m (NeZero.pos m) hz.1 hz.2.le
  let hpP := discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ
  let νT := discreteFairSeedLaw n m (1/(m:ℝ)) (discreteTargetFailureBudget m J) hT hpT
  let νP := discreteFairSeedLaw n m (discretePolicyAccuracy m lo) (discretePolicyFailureBound n m J) hP hpP
  let T := discreteFairTargetCall (n:=n) (m:=m) _ _ hT hpT
  let E := publicCalibrationKeyFairCall (n:=n) (m:=m) _ _ hP hpP
  let C := discreteClockEstimate f E
  have hTMeas := measurable_discreteFairTargetCall (n:=n) (m:=m) _ _ hT hpT
  have hCMeas := measurable_discreteClockEstimate hf E (measurable_publicCalibrationKeyFairCall _ _ hP hpP)
  have hUnit : ∀ᵐ q ∂P.reservoirLaw m,∀ i l,q i l∈Icc (0:ℝ) 1 := by
    simp only [ae_all_iff]
    intro i l
    exact (P.reservoir_coordinate_measurePreserving m i l).quasiMeasurePreserving.ae ((P.nonnegative i).and (hcap i))
  apply hMain n m J P hcap hMean hM hCount _ _ νT νP T C hTMeas hCMeas hJ hSize
  · intro _ j
    filter_upwards [hUnit] with q hq
    exact discreteFairTargetCall_correct _ _ hT hpT (calibratedReservoir q) (calibratedReservoir_unit q hq)
      ((calibratedReservoir_design_count q).trans (calibratedCountCutoff_le_targetCountCutoff m))
      ⟨hz.1.le.trans (familyCoefficient_range hz.2.le J j.val).1,
        (familyCoefficient_range hz.2.le J j.val).2.trans (by norm_num)⟩
  · intro _ q hq0 hq1 A u z hu hzz
    exact discreteFairClockCall_correct _ _ hP hpP f hδ hm hRound hMesh (calibratedReservoir q)
      (calibratedReservoir_unit q (fun i l => ⟨hq0 i l,hq1 i l⟩))
      ((calibratedReservoir_design_count q).trans (calibratedCountCutoff_le_targetCountCutoff m)) A hu hzz

end ProphetSecretary.Statistics.Calibration
