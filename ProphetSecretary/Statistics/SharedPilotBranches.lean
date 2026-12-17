import ProphetSecretary.Statistics.SharedPilotConditioning
import ProphetSecretary.Statistics.SharedPilotSimulation
import ProphetSecretary.Model.PolicyRewardConditioning

/-!
# The actual learner's conditional branches

Holding the common pilot fixed leaves only independent inner samples,
tags and policy seeds. The positive branch is the normalized cap lift;
the zero branch is first positive retention.
-/

open MeasureTheory Set
open scoped Classical NNReal
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model
variable {n m : ℕ}

noncomputable def observedCap (hm : 1≤m) (a : Observed n m) : ℝ≥0 :=
  Instance.sharedPilotCap ⟨scaleValue hm a,scaleValue_nonnegative hm a⟩

lemma pilotInput_reassemble (L : Learner n (2*m)) (a : Observed n m) (r : Fresh m L) :
    pilotInput L (reassemble L (a,r))=a := by
  simp only [pilotInput,reassemble,MeasurableEquiv.apply_symm_apply]

lemma cutoffAt_reassemble (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) (r : Fresh m L) :
    cutoffAt hm L (reassemble L (a,r))=outerCutoff m hm a := by
  rw [cutoffAt,pilotInput_reassemble]

lemma scaleAt_reassemble (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) (r : Fresh m L) :
    scaleAt hm L (reassemble L (a,r))=scaleValue hm a := by
  rw [scaleAt,pilotInput_reassemble]

lemma innerTraining_reassemble (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) (r : Fresh m L) :
    innerTraining hm L (reassemble L (a,r))=transformedReservoir (outerCutoff m hm a) (observedCap hm a) r.1 := by
  unfold innerTraining
  rw [cutoffAt_reassemble,scaleAt_reassemble]
  simp only [reassemble,MeasurableEquiv.apply_symm_apply]
  rfl

lemma displayedObservation_reassemble (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) (r : Fresh m L) :
    displayedObservation hm L (reassemble L (a,r))=
      (fun i x => unitDisplay (observedCap hm a) (retainAboveTag (outerCutoff m hm a) (x,r.2.1 i))) := by
  funext i x
  unfold displayedObservation retainedObservation
  rw [scaleAt_reassemble,cutoffAt_reassemble]
  rfl

lemma frozenReward_positive (P : Instance n) (hm : 1≤m) (L : Learner n (2*m))
    (a : Observed n m) (hB : 0<scaleValue hm a) (r : Fresh m L) :
    frozenReward P hm L (reassemble L (a,r))=
      ∫ ω : World n Unit, (fixedRawResponse P m (outerCutoff m hm a) (observedCap hm a) L).rule.reward
        r Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()) := by
  have hB' : scaleAt hm L (reassemble L (a,r))≠0 := by
    rw [scaleAt_reassemble]
    exact ne_of_gt hB
  have hRule : (learner hm L).frozenRule (reassemble L (a,r)).1 (reassemble L (a,r)).2=
      (fixedRawResponse P m (outerCutoff m hm a) (observedCap hm a) L).rule.pullbackSeed (fun _ : Unit => r) := by
    apply congrArg Policy.mk
    funext s t i x H
    change (learner hm L).policy.decide (reassemble L (a,r)) t i x H=
      L.policy.decide (transformedReservoir (outerCutoff m hm a) (observedCap hm a) r.1,r.2.2) t i
        (unitDisplay (observedCap hm a) (retainAboveTag (outerCutoff m hm a) (x,r.2.1 i)))
        (mapHistoryValuesBy (fun j v => unitDisplay (observedCap hm a) (retainAboveTag (outerCutoff m hm a) (v,r.2.1 j))) H)
    rw [learner_decide]
    change (if scaleAt hm L (reassemble L (a,r))=0 then _ else _) = _
    rw [if_neg hB']
    change L.policy.decide (innerTraining hm L (reassemble L (a,r)),innerSeed L (reassemble L (a,r)))
      t i (displayedObservation hm L (reassemble L (a,r)) i x)
      (mapHistoryValuesBy (displayedObservation hm L (reassemble L (a,r))) H)=_
    rw [innerTraining_reassemble,displayedObservation_reassemble]
    rfl
  change (∫ ω : World n Unit, ((learner hm L).frozenRule (reassemble L (a,r)).1 (reassemble L (a,r)).2).reward
    ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()))=_
  rw [hRule]
  rfl

theorem conditionalReward_positive (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) (hB : 0<scaleValue hm a) :
    conditionalReward P hm L a=(fixedRawResponse P m (outerCutoff m hm a) (observedCap hm a) L).expectedReward P := by
  unfold conditionalReward
  simp_rw [frozenReward_positive P hm L a hB]
  exact (fixedRawResponse P m (outerCutoff m hm a) (observedCap hm a) L).integral_seedFirstReward P hP

noncomputable def zeroSeedMap (L : Learner n (2*m)) (p : FreshInput m L) : (Fin n → ℝ) × Unit := (p.2.1,())

lemma zeroSeedMap_measurePreserving (P : Instance n) (t : ℝ × ℝ) (L : Learner n (2*m)) :
    MeasurePreserving (zeroSeedMap L) (freshInputLaw P m L) ((firstPositivePolicy n).taggedRetainedPullback t).seedLaw := by
  let μ := (P.reservoirLaw (2*m)).prod (outerTagRowsLaw n (2*m))
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hConst : MeasurePreserving (fun _ : L.Seed => ()) L.seedLaw (Measure.dirac ()) := by
    refine ⟨measurable_const,?_⟩
    simp only [Measure.map_const,measure_univ,one_smul]
  exact ((MeasurePreserving.id (Instance.clocksLaw n)).prod hConst).comp
    (measurePreserving_snd (μ:=μ) (ν:=(Instance.clocksLaw n).prod L.seedLaw))

noncomputable def fixedZeroResponse (P : Instance n) (t : ℝ × ℝ) (L : Learner n (2*m)) : RandomizedPolicy n :=
  ((firstPositivePolicy n).taggedRetainedPullback t).pullbackSeed (freshInputLaw P m L)
    (zeroSeedMap L) (zeroSeedMap_measurePreserving P t L).measurable

lemma frozenReward_zero (P : Instance n) (hm : 1≤m) (L : Learner n (2*m))
    (a : Observed n m) (hB : scaleValue hm a=0) (r : Fresh m L) :
    frozenReward P hm L (reassemble L (a,r))=
      ∫ ω : World n Unit, (fixedZeroResponse P (outerCutoff m hm a) L).rule.reward
        r Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()) := by
  have hB' : scaleAt hm L (reassemble L (a,r))=0 := by rwa [scaleAt_reassemble]
  have hRule : (learner hm L).frozenRule (reassemble L (a,r)).1 (reassemble L (a,r)).2=
      (fixedZeroResponse P (outerCutoff m hm a) L).rule.pullbackSeed (fun _ : Unit => r) := by
    apply congrArg Policy.mk
    funext s t i x H
    change (learner hm L).policy.decide (reassemble L (a,r)) t i x H=_
    rw [learner_decide]
    change (if scaleAt hm L (reassemble L (a,r))=0 then _ else _) = _
    rw [if_pos hB']
    change (if 0<retainedObservation hm L (reassemble L (a,r)) i x then true else false)=_
    unfold retainedObservation
    rw [cutoffAt_reassemble]
    rfl
  change (∫ ω : World n Unit, ((learner hm L).frozenRule (reassemble L (a,r)).1 (reassemble L (a,r)).2).reward
    ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()))=_
  rw [hRule]
  rfl

theorem conditionalReward_zero (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) (hB : scaleValue hm a=0) :
    conditionalReward P hm L a=(fixedZeroResponse P (outerCutoff m hm a) L).expectedReward P := by
  unfold conditionalReward
  simp_rw [frozenReward_zero P hm L a hB]
  exact (fixedZeroResponse P (outerCutoff m hm a) L).integral_seedFirstReward P hP

lemma conditionalReward_nonnegative (P : Instance n) (hm : 1≤m) (L : Learner n (2*m)) (a : Observed n m) :
    0≤conditionalReward P hm L a :=
  integral_nonneg (fun _r => ((learner hm L).frozenRandomizedPolicy _ _).expectedReward_nonnegative P)

end ProphetSecretary.Statistics.SharedPilot
