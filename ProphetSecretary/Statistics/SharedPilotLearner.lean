import ProphetSecretary.Statistics.SharedPilotTraining
import ProphetSecretary.Statistics.SharedPilotGuarantee
import ProphetSecretary.Model.ValueTransform

/-!
# The law-independent learner with one shared pilot

The pilot is read once. Two fresh blocks train the supplied bounded
learner. Every observation keeps its identity even when transformed to
zero, and the online callback receives only the transformed prefix.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ}

abbrev Seed (m : ℕ) (L : Learner n (2*m)) :=
  (Fin m → Fin n → ℝ) × ((Fin (2*m) → Fin n → ℝ) × ((Fin n → ℝ) × L.Seed))

noncomputable def seedLaw (m : ℕ) (L : Learner n (2*m)) : Measure (Seed m L) :=
  (outerTagRowsLaw n m).prod ((outerTagRowsLaw n (2*m)).prod ((Instance.clocksLaw n).prod L.seedLaw))

instance seedLaw_probability (m : ℕ) (L : Learner n (2*m)) : IsProbabilityMeasure (seedLaw m L) := by
  unfold seedLaw
  infer_instance

abbrev Input (m : ℕ) (L : Learner n (2*m)) := Reservoir n (sampleBudget m) × Seed m L

noncomputable def pilotInput (L : Learner n (2*m)) (p : Input m L) :
    Reservoir n m × (Fin m → Fin n → ℝ) := ((trainingBlocks n m p.1).1,p.2.1)

lemma measurable_pilotInput (L : Learner n (2*m)) : Measurable (pilotInput L) :=
  (measurable_fst.comp ((trainingBlocks n m).measurable.comp measurable_fst)).prodMk
    (measurable_fst.comp measurable_snd)

noncomputable def scaleValue (hm : 1≤m) (p : Reservoir n m × (Fin m → Fin n → ℝ)) : ℝ :=
  if hn : 0<n then max 0 (ofLex (scaleTagged hn hm p)).1 else 0

lemma scaleValue_nonnegative (hm : 1≤m) (p : Reservoir n m × (Fin m → Fin n → ℝ)) :
    0≤scaleValue hm p := by
  unfold scaleValue
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma measurable_scaleValue (hm : 1≤m) : Measurable (scaleValue (n:=n) hm) := by
  unfold scaleValue
  split_ifs with hn
  · exact measurable_const.max (measurable_fst.comp (measurable_ofTaggedValue.comp (measurable_scaleTagged hn hm)))
  · exact measurable_const

noncomputable def cutoffAt (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) : ℝ × ℝ :=
  outerCutoff m hm (pilotInput L p)

noncomputable def scaleAt (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) : ℝ :=
  scaleValue hm (pilotInput L p)

noncomputable def unitDisplay (H y : ℝ) : ℝ := max 0 (min 1 (y/H))

lemma measurable_unitDisplay : Measurable (fun p : ℝ × ℝ => unitDisplay p.1 p.2) :=
  measurable_const.max (measurable_const.min (measurable_snd.div measurable_fst))

noncomputable def innerTraining (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) : Reservoir n (2*m) :=
  fun i r => unitDisplay (128*scaleAt hm L p)
    (retainAboveTag (cutoffAt hm L p) ((trainingBlocks n m p.1).2 i r,p.2.2.1 r i))

def innerSeed (L : Learner n (2*m)) (p : Input m L) : L.Seed := p.2.2.2.2

def onlineTags (L : Learner n (2*m)) (p : Input m L) : Fin n → ℝ := p.2.2.2.1

noncomputable def retainedObservation (hm : 1≤m) (L : Learner n (2*m))
    (p : Input m L) (i : Fin n) (x : ℝ) : ℝ :=
  retainAboveTag (cutoffAt hm L p) (x,onlineTags L p i)

noncomputable def displayedObservation (hm : 1≤m) (L : Learner n (2*m))
    (p : Input m L) (i : Fin n) (x : ℝ) : ℝ :=
  unitDisplay (128*scaleAt hm L p) (retainedObservation hm L p i x)

lemma measurable_cutoffAt (hm : 1≤m) (L : Learner n (2*m)) : Measurable (cutoffAt hm L) :=
  (measurable_outerCutoff m hm).comp (measurable_pilotInput L)

lemma measurable_scaleAt (hm : 1≤m) (L : Learner n (2*m)) : Measurable (scaleAt hm L) :=
  (measurable_scaleValue hm).comp (measurable_pilotInput L)

lemma measurable_innerTraining (hm : 1≤m) (L : Learner n (2*m)) : Measurable (innerTraining hm L) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro r
  have hV : Measurable (fun p : Input m L => (trainingBlocks n m p.1).2 i r) := (measurable_pi_apply r).comp ((measurable_pi_apply i).comp
    (measurable_snd.comp ((trainingBlocks n m).measurable.comp measurable_fst)))
  have hA : Measurable (fun p : Input m L => p.2.2.1 r i) := (measurable_pi_apply i).comp ((measurable_pi_apply r).comp (measurable_fst.comp
    (measurable_snd.comp measurable_snd)))
  have hY := measurable_retainAboveTag.comp ((measurable_cutoffAt hm L).prodMk (hV.prodMk hA))
  exact measurable_unitDisplay.comp ((measurable_const.mul (measurable_scaleAt hm L)).prodMk hY)

lemma measurable_retainedObservation (hm : 1≤m) (L : Learner n (2*m)) (i : Fin n) :
    Measurable (fun p : Input m L × ℝ => retainedObservation hm L p.1 i p.2) :=
  measurable_retainAboveTag.comp (((measurable_cutoffAt hm L).comp measurable_fst).prodMk
    (measurable_snd.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))))

lemma measurable_displayedObservation (hm : 1≤m) (L : Learner n (2*m)) (i : Fin n) :
    Measurable (fun p : Input m L × ℝ => displayedObservation hm L p.1 i p.2) :=
  measurable_unitDisplay.comp ((measurable_const.mul ((measurable_scaleAt hm L).comp measurable_fst)).prodMk
    (measurable_retainedObservation hm L i))

noncomputable def policy (hm : 1≤m) (L : Learner n (2*m)) : Policy (Input m L) n where
  decide p t i x H := if scaleAt hm L p=0 then
    ((firstPositiveRule Unit n).pullbackValuesBy (fun _ => ()) (retainedObservation hm L)).decide p t i x H
  else (L.policy.pullbackValuesBy (fun p => (innerTraining hm L p,innerSeed L p))
    (displayedObservation hm L)).decide p t i x H

lemma policy_isMeasurable (hm : 1≤m) (L : Learner n (2*m)) : (policy hm L).IsMeasurable := by
  have hPos := (firstPositiveRule Unit n).pullbackValuesBy_isMeasurable
    (firstPositiveRule_isMeasurable (Seed:=Unit) (n:=n)) (fun _ : Input m L => ()) measurable_const
      (retainedObservation hm L) (measurable_retainedObservation hm L)
  have hs : Measurable (innerSeed L) := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hBound := L.policy.pullbackValuesBy_isMeasurable L.policy_isMeasurable
    (fun p => (innerTraining hm L p,innerSeed L p)) ((measurable_innerTraining hm L).prodMk hs)
    (displayedObservation hm L) (measurable_displayedObservation hm L)
  exact hPos.ite (measurableSet_eq_fun ((measurable_scaleAt hm L).comp measurable_fst) measurable_const) hBound

noncomputable def learner (hm : 1≤m) (L : Learner n (2*m)) : Learner n (sampleBudget m) :=
  Learner.ofSamplePolicy (Seed m L) (seedLaw m L) (policy hm L) (policy_isMeasurable hm L)

lemma learner_decide (hm : 1≤m) (L : Learner n (2*m))
    (p : Input m L) (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (learner hm L).policy.decide p t i x H=(policy hm L).decide p t i x H :=
  Learner.ofSamplePolicy_decide _ _ _ _ p.1 p.2 t i x H

lemma learner_hardBudget (hm : 1≤m) (L : Learner n (2*m))
    (r : Seed m L) (y : Reservoir n (sampleBudget m)) (i : Fin n) :
    requests (trainingTranscript (learner hm L).request r y) i≤3*m := by
  rw [← sampleBudget_eq]
  exact (learner hm L).hard_budget r y i

end ProphetSecretary.Statistics.SharedPilot
