import ProphetSecretary.Statistics.DiscreteOfflineStatistics
import ProphetSecretary.Statistics.CalibratedClippedLearner
import ProphetSecretary.Model.PolicySeedScalarTransport

/-!
# Selected empirical regret on the actual offline experiment

Regrouping the first block, target-query bank and independent validation
profiles gives the genuine first-block / auxiliary-randomness law used
by selected empirical optimization. The exact comparison policy uses
the empirical-or-zero rows at the actual selected coefficient.
-/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed] [NeZero m]

abbrev DiscreteRegretAuxiliary (n m J : ℕ) (TSeed PSeed : Type) :=
  (Fin (J+1) → TSeed) × (Fin m → World n (PolicyQueryArray n J PSeed) × ℝ)

noncomputable def discreteRegretAuxiliaryLaw (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed) :
    Measure (DiscreteRegretAuxiliary n m J TSeed PSeed) :=
  (Measure.pi (fun _ : Fin (J+1) => νT)).prod
    (Measure.pi (fun _ : Fin m => (P.worldLaw (policyQueryArrayLaw (J:=J) νP)).prod Instance.uniformClock))

instance (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    IsProbabilityMeasure (discreteRegretAuxiliaryLaw (m:=m) (J:=J) P νT νP) := by unfold discreteRegretAuxiliaryLaw; infer_instance

noncomputable def discreteReservoirAuxEquiv : DiscreteOfflineData n m J TSeed PSeed ≃ᵐ
    Reservoir n m × DiscreteRegretAuxiliary n m J TSeed PSeed :=
  (MeasurableEquiv.prodAssoc : DiscreteOfflineData n m J TSeed PSeed ≃ᵐ
      (((Fin n × Fin m) → ℝ) × DiscreteRegretAuxiliary n m J TSeed PSeed)).trans
    (reservoirCoordinates.symm.prodCongr (MeasurableEquiv.refl _))

omit [NeZero m] in
lemma discreteReservoirAuxEquiv_measurePreserving (P : Instance n)
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    MeasurePreserving (discreteReservoirAuxEquiv (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed))
      (discreteOfflineDataLaw P νT νP) ((P.reservoirLaw m).prod (discreteRegretAuxiliaryLaw P νT νP)) :=
  ((P.reservoirCoordinates_symm_measurePreserving m).prod (MeasurePreserving.id (discreteRegretAuxiliaryLaw P νT νP))).comp
    (measurePreserving_prodAssoc (P.trainingCoordinateLaw m) (Measure.pi (fun _ : Fin (J+1) => νT))
      (Measure.pi (fun _ : Fin m => (P.worldLaw (policyQueryArrayLaw (J:=J) νP)).prod Instance.uniformClock)))

noncomputable def conditionalDiscreteExactPolicy (νP : Measure PSeed) [IsProbabilityMeasure νP]
    {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) : RandomizedPolicy n :=
  RandomizedPolicy.ofRule (policyQueryArrayLaw (n:=n) (J:=J) νP)
    (canonicalCappedPolicy (totalEmpiricalInstance (calibratedReservoir (discreteOfflineEmpiricalBlock d)))
      (discreteOfflineCoefficient lo hi targetEstimate policyEstimate d))
    (canonicalCappedPolicy_isMeasurable _ (totalEmpiricalInstance_integrable _)
      (hlo.trans (discreteOfflineCoefficient_range hlh targetEstimate policyEstimate d).1))

lemma calibratedExactLearner_frozen_scalarObjective {Seed : Type} [MeasurableSpace Seed]
    (ν : Measure Seed) [IsProbabilityMeasure ν] (Z : Reservoir n m × Seed → ℝ) (hZ : Measurable Z)
    (y : Reservoir n m) (r : Seed) (hz : 0≤Z (y,r)) (P : Instance n) :
    ((calibratedExactLearner ν Z hZ).frozenRandomizedPolicy y r).scalarObjective P 1 (Z (y,r))=
      ((totalEmpiricalInstance (calibratedReservoir y)).canonicalCappedRandomizedPolicy
        (totalEmpiricalInstance_integrable _) (Z (y,r)) hz).scalarObjective P 1 (Z (y,r)) := by
  have hRule := calibratedExactLearner_frozenRule ν Z hZ y r hz
  change (∫ ω : World n Unit,1*((calibratedExactLearner ν Z hZ).frozenRule y r).reward ω.2.2 Finset.univ ω.1 ω.2.1+
    Z (y,r)*((calibratedExactLearner ν Z hZ).frozenRule y r).stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()))=_
  simp_rw [hRule]
  rfl

/-- Exact selected empirical regret for the actual independent target
and validation experiment, with the deterministic count cutoff. -/
theorem discreteOfflineExact_regret_control (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hM : P.expectedMaximum≤1/64)
    (hm : 2≤m) (hCount : P.positiveCount≤2*Real.log (m:ℝ))
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => targetEstimate p.1 p.2.1 p.2.2))
    (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      policyEstimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Integrable (fun d => optimalScalarValue P 1 (discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate d)-
      (conditionalDiscreteExactPolicy νP hlo.le hlh targetEstimate policyEstimate d).scalarObjective P 1
        (discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate d))
      (discreteOfflineDataLaw (m:=m) (J:=J) P νT νP) ∧
    (∫ d,optimalScalarValue P 1 (discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate d)-
      (conditionalDiscreteExactPolicy νP hlo.le hlh targetEstimate policyEstimate d).scalarObjective P 1
        (discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate d)
      ∂discreteOfflineDataLaw (m:=m) (J:=J) P νT νP)≤
      (empiricalCandidateRegretConstant lo (1/4)+1)*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/(m:ℝ) := by
  let E := discreteReservoirAuxEquiv (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed)
  let Z := discreteOfflineCoefficient (J:=J) lo (1/4) targetEstimate policyEstimate
  let Z' : Reservoir n m × DiscreteRegretAuxiliary n m J TSeed PSeed → ℝ := Z ∘ E.symm
  let ν := discreteRegretAuxiliaryLaw (m:=m) (J:=J) P νT νP
  have hZ : Measurable Z' := (measurable_discreteOfflineCoefficient lo (1/4) targetEstimate policyEstimate hT hC).comp E.symm.measurable
  have hRange (p) : Z' p∈Icc lo (1/4:ℝ) := discreteOfflineCoefficient_range hlh targetEstimate policyEstimate (E.symm p)
  let L := calibratedExactLearner ν Z' hZ
  have hP := P.integrable_maximum_of_bounded hcap
  have hI : Integrable (fun p : Reservoir n m × DiscreteRegretAuxiliary n m J TSeed PSeed => optimalScalarValue P 1 (Z' p)-
      (L.frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z' p)) ((P.reservoirLaw m).prod ν) :=
    L.integrable_selectedRegret P hP hZ (fun p => hlo.le.trans (hRange p).1)
      (Filter.Eventually.of_forall (fun p => (hRange p).2))
  have hMP := discreteReservoirAuxEquiv_measurePreserving (m:=m) (J:=J) P νT νP
  have hMap := hMP.hasLaw.integral_comp hI.aestronglyMeasurable
  have hAlign (d : DiscreteOfflineData n m J TSeed PSeed) :
      optimalScalarValue P 1 (Z' (E d))-(L.frozenRandomizedPolicy (E d).1 (E d).2).scalarObjective P 1 (Z' (E d))=
      optimalScalarValue P 1 (Z d)-(conditionalDiscreteExactPolicy νP hlo.le hlh targetEstimate policyEstimate d).scalarObjective P 1 (Z d) := by
    have hZeq : Z' (E d)=Z d := by simp only [Z',Function.comp_apply,E.symm_apply_apply]
    rw [hZeq]
    apply congrArg (fun x : ℝ => optimalScalarValue P 1 (Z d)-x)
    have hScalar := calibratedExactLearner_frozen_scalarObjective ν Z' hZ (E d).1 (E d).2
      (hlo.le.trans (hRange (E d)).1) P
    simp only [Prod.eta,hZeq] at hScalar
    apply hScalar.trans
    exact (Instance.canonicalCapped_scalarObjective_seed_invariant
      (totalEmpiricalInstance (calibratedReservoir (discreteOfflineEmpiricalBlock d))) P
      (totalEmpiricalInstance_integrable _) hP (policyQueryArrayLaw (n:=n) (J:=J) νP) (Z d)
      (hlo.le.trans (discreteOfflineCoefficient_range hlh targetEstimate policyEstimate d).1)).symm
  refine ⟨(hMP.integrable_comp_of_integrable hI).congr (Filter.Eventually.of_forall hAlign),?_⟩
  have hRate := calibratedExactLearner_expected_regret_le P hcap hM hm hCount ν hZ hlo hlh hRange
  calc
    _ = ∫ d,optimalScalarValue P 1 (Z' (E d))-(L.frozenRandomizedPolicy (E d).1 (E d).2).scalarObjective P 1 (Z' (E d))
        ∂discreteOfflineDataLaw P νT νP := integral_congr_ae (Filter.Eventually.of_forall (fun d => (hAlign d).symm))
    _ = _ := hMap
    _ ≤ _ := hRate

end ProphetSecretary.Statistics.Calibration
