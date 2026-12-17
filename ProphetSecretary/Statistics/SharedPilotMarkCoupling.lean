import ProphetSecretary.Statistics.SharedPilotLearner
import ProphetSecretary.Statistics.OuterCutoffRounding

/-!
# Reserved marks for the shared pilot

The same pilot supplies both order statistics. Rounding all reserved marks
preserves its numerical scale and, away from collisions, every retention
comparison and every action of the full learner.
-/

set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability

abbrev MarkIndex (n m : ℕ) := (Fin n × Fin m) ⊕ ((Fin n × Fin (2*m)) ⊕ Fin n)

def markSlots (n m : ℕ) : ℕ := n*(sampleBudget m+1)

def markIndexEquiv (n m : ℕ) : MarkIndex n m ≃ Fin (markSlots n m) :=
  let a := (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv
  let b := (Equiv.sumCongr finProdFinEquiv a).trans finSumFinEquiv
  b.trans (finCongr (by unfold markSlots sampleBudget; ring))

abbrev Marks (n m : ℕ) (K : Type) :=
  (Fin m → Fin n → K) × ((Fin (2*m) → Fin n → K) × (Fin n → K))

def unpackMarks {n m : ℕ} {K : Type} (u : Fin (markSlots n m) → K) : Marks n m K :=
  let e := markIndexEquiv n m
  (fun r i => u (e (.inl (i,r))),fun r i => u (e (.inr (.inl (i,r)))),fun i => u (e (.inr (.inr i))))

noncomputable def marksLaw (n m : ℕ) : Measure (Marks n m ℝ) :=
  (outerTagRowsLaw n m).prod ((outerTagRowsLaw n (2*m)).prod (Instance.clocksLaw n))

instance (n m : ℕ) : IsProbabilityMeasure (marksLaw n m) := by unfold marksLaw; infer_instance

lemma unpackMarks_measurePreserving (n m : ℕ) :
    MeasurePreserving (unpackMarks (n:=n) (m:=m) (K:=ℝ)) (Instance.clocksLaw (markSlots n m)) (marksLaw n m) := by
  let μ := Instance.uniformClock
  let e := markIndexEquiv n m
  have h0 := (measurePreserving_piCongrLeft (fun _ : Fin (markSlots n m) => μ) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (markSlots n m) => ℝ) e)
  have h1 := measurePreserving_sumPiEquivProdPi (fun _ : MarkIndex n m => μ)
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : (Fin n × Fin (2*m)) ⊕ Fin n => μ)
  let P : Instance n := {
    law := fun _ => μ
    probability := fun _ => inferInstance
    nonnegative := fun _ => (show ∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc).mono (fun _ h => h.1) }
  have hr0 := (outerRoundCoordinates_measurePreserving P m).symm (outerRoundCoordinates n m)
  have hr1 := (outerRoundCoordinates_measurePreserving P (2*m)).symm (outerRoundCoordinates n (2*m))
  have h3 := hr0.prod (hr1.prod (MeasurePreserving.id (Instance.clocksLaw n)))
  exact h3.comp (((MeasurePreserving.id _).prod h2).comp (h1.comp h0))

def seedFromMarks {n m : ℕ} (L : Learner n (2*m)) (u : Marks n m ℝ) (s : L.Seed) : Seed m L :=
  (u.1,u.2.1,u.2.2,s)

lemma seedFromMarks_measurePreserving {n m : ℕ} (L : Learner n (2*m)) :
    MeasurePreserving (fun p : Marks n m ℝ × L.Seed => seedFromMarks L p.1 p.2)
      ((marksLaw n m).prod L.seedLaw) (seedLaw m L) := by
  let A := outerTagRowsLaw n m
  let B := outerTagRowsLaw n (2*m)
  let C := Instance.clocksLaw n
  exact ((MeasurePreserving.id A).prod (measurePreserving_prodAssoc B C L.seedLaw)).comp
    (measurePreserving_prodAssoc A (B.prod C) L.seedLaw)

lemma scaleTagged_rounding {n m : ℕ} (hn : 0<n) (hm : 1≤m) (N : ℕ) (hN : 0<N)
    (q : Reservoir n m) (u : Fin m → Fin n → ℝ) :
    scaleTagged hn hm (q,fun r i => uniformGridRound N hN (u r i))=
      roundTaggedValue N hN (scaleTagged hn hm (q,u)) := by
  unfold scaleTagged
  have hRows : (fun r => outerTaggedMaximum hn
      (taggedTrainingRows q (fun r i => uniformGridRound N hN (u r i)) r))=
      roundTaggedValue N hN ∘ (fun r => outerTaggedMaximum hn (taggedTrainingRows q u r)) := by
    funext r
    exact outerTaggedMaximum_rounding hn N hN (fun i => (q i r,u r i))
  rw [hRows]
  exact (sampleOrderStatistic_map _ _ _ _ (monotone_roundTaggedValue N hN) _).symm

lemma scaleValue_rounding {n m : ℕ} (hn : 0<n) (hm : 1≤m) (N : ℕ) (hN : 0<N)
    (q : Reservoir n m) (u : Fin m → Fin n → ℝ) :
    scaleValue hm (q,fun r i => uniformGridRound N hN (u r i))=scaleValue hm (q,u) := by
  simp only [scaleValue,dif_pos hn,scaleTagged_rounding hn hm N hN,roundTaggedValue,ofLex_toLex]

lemma policy_unpackMarks_rounding {n m N : ℕ} (hn : 0<n) (hm : 1≤m) (hN : 0<N)
    (L : Learner n (2*m)) (y : Reservoir n (sampleBudget m)) (s : L.Seed)
    (u : Fin (markSlots n m) → ℝ)
    (hu : Function.Injective (fun j => uniformGridIndex N hN (u j))) :
    let p := (y,seedFromMarks L (unpackMarks u) s)
    let p' := (y,seedFromMarks L (unpackMarks (fun j => uniformGridRound N hN (u j))) s)
    ∀ t i x H,(policy hm L).decide p' t i x H=(policy hm L).decide p t i x H := by
  dsimp only
  let u' := fun j => uniformGridRound N hN (u j)
  let p : Input m L := (y,seedFromMarks L (unpackMarks u) s)
  let p' : Input m L := (y,seedFromMarks L (unpackMarks u') s)
  let blocks := trainingBlocks n m y
  have hScale : scaleAt hm L p'=scaleAt hm L p := scaleValue_rounding hn hm N hN blocks.1 (unpackMarks u).1
  have hRet := retainAboveOuterCutoff_rounding hn m hm hN (fun r i => blocks.1 i r) u hu
    (fun r i => markIndexEquiv n m (.inl (i,r)))
  have hInner : innerTraining hm L p'=innerTraining hm L p := by
    unfold innerTraining
    rw [hScale]
    funext i r
    exact congrArg (unitDisplay (128*scaleAt hm L p))
      (hRet (markIndexEquiv n m (.inr (.inl (i,r)))) (blocks.2 i r))
  have hOnline (i : Fin n) (x : ℝ) : retainedObservation hm L p' i x=retainedObservation hm L p i x :=
    hRet (markIndexEquiv n m (.inr (.inr i))) x
  have hDisplay : displayedObservation hm L p'=displayedObservation hm L p := by
    funext i x
    unfold displayedObservation
    rw [hScale,hOnline]
  intro t i x H
  change (policy hm L).decide p' t i x H=(policy hm L).decide p t i x H
  simp only [policy,hScale]
  split_ifs
  · simp only [Policy.pullbackValuesBy,hOnline,firstPositiveRule]
  · simp only [Policy.pullbackValuesBy,hInner,hDisplay]
    rfl

end ProphetSecretary.Statistics.SharedPilot
