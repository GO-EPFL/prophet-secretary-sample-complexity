import ProphetSecretary.Statistics.SharedPilotConcentration
import ProphetSecretary.Model.SharedPilotRetention
import ProphetSecretary.Statistics.OuterCutoff

/-!
# Joint cutoff and scale guarantee for one shared pilot

Both empirical order statistics are functions of the same block. A
union bound combines their failure events without an independence premise.
-/

open MeasureTheory Set
open scoped Classical NNReal

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability

noncomputable def scaleGood {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 1≤m) :
    Set (Reservoir n m × (Fin m → Fin n → ℝ)) :=
  (outerCutoffRoundScores P hn m) ⁻¹' scaleGoodUniform m hm

lemma scaleGood_iff {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) :
    p∈scaleGood P hn hm ↔
      1/512≤1-P.taggedVoidProbability (ofLex (scaleTagged hn hm p)) ∧
      1-P.taggedVoidProbability (ofLex (scaleTagged hn hm p))≤1/128 := by
  unfold scaleGood scaleGoodUniform
  simp only [Set.mem_preimage,Set.mem_setOf_eq,scale_score]

lemma measurableSet_scaleGood {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 1≤m) :
    MeasurableSet (scaleGood P hn hm) :=
  (measurableSet_scaleGoodUniform m hm).preimage (outerCutoffRoundScores_measurePreserving P hn m).measurable

lemma scaleGood_failure {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 268435456≤m) :
    (outerCutoffDataLaw P m).real (scaleGood P hn (by omega))ᶜ≤1/(m:ℝ) := by
  have mp := outerCutoffRoundScores_measurePreserving P hn m
  have hs := (measurableSet_scaleGoodUniform m (by omega : 1≤m)).compl
  have h := map_measureReal_apply (μ:=outerCutoffDataLaw P m) mp.measurable hs
  rw [mp.map_eq] at h
  change (outerCutoffDataLaw P m).real
    (outerCutoffRoundScores P hn m ⁻¹' (scaleGoodUniform m (by omega : 1≤m))ᶜ)≤_
  rw [←h]
  exact scaleGoodUniform_failure hm

noncomputable def goodPilot {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 1≤m) :
    Set (Reservoir n m × (Fin m → Fin n → ℝ)) :=
  {p | (P.retainedAtTag (outerCutoff m hm p)).positiveCount≤2*Real.log (m:ℝ)} ∩ scaleGood P hn hm

lemma measurableSet_goodPilot {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 1≤m) :
    MeasurableSet (goodPilot P hn hm) := by
  have hc := (measurableSet_outerCutoff_positiveCount_failure P m hm).compl
  have he : {p : Reservoir n m × (Fin m → Fin n → ℝ) |
      (P.retainedAtTag (outerCutoff m hm p)).positiveCount≤2*Real.log (m:ℝ)}=
      {p | 2*Real.log (m:ℝ)<(P.retainedAtTag (outerCutoff m hm p)).positiveCount}ᶜ := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_lt]
  unfold goodPilot
  rw [he]
  exact hc.inter (measurableSet_scaleGood P hn hm)

/-- The shared cutoff and scale fail with probability at most `2/m`. -/
theorem goodPilot_probability {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 268435456≤m) :
    1-2/(m:ℝ)≤(outerCutoffDataLaw P m).real (goodPilot P hn (by omega)) := by
  have he : (goodPilot P hn (by omega))ᶜ=
      {p | 2*Real.log (m:ℝ)<(P.retainedAtTag (outerCutoff m (by omega) p)).positiveCount} ∪
      (scaleGood P hn (by omega))ᶜ := by
    ext p
    simp only [goodPilot,Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_union,
      not_and_or,not_le]
  have hFail : (outerCutoffDataLaw P m).real (goodPilot P hn (by omega))ᶜ≤2/(m:ℝ) := by
    rw [he]
    exact (measureReal_union_le _ _).trans
      ((add_le_add (outerCutoff_positiveCount_probability P m (by omega)) (scaleGood_failure P hn hm)).trans_eq (by ring))
  rw [probReal_compl_eq_one_sub (measurableSet_goodPilot P hn (by omega))] at hFail
  linarith only [hFail]

lemma goodPilot_probability_failure {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 268435456≤m) :
    (outerCutoffDataLaw P m).real (goodPilot P hn (by omega))ᶜ≤2/(m:ℝ) := by
  rw [probReal_compl_eq_one_sub (measurableSet_goodPilot P hn (by omega))]
  have h := goodPilot_probability P hn hm
  linarith only [h]

lemma scaleGood_nonnegative {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) (hp : p∈scaleGood P hn hm) :
    0≤(ofLex (scaleTagged hn hm p)).1 := by
  let s := ofLex (scaleTagged hn hm p)
  have hq := ((scaleGood_iff P hn hm p).mp hp).2
  by_contra hs
  have hV : ∀ᵐ z ∂P.taggedValuesLaw, 0≤(z (⟨0,hn⟩ : Fin n)).1 :=
    (P.taggedValues_projection_measurePreserving).quasiMeasurePreserving.ae
      (P.ae_nonnegative.mono (fun x hx => hx ⟨0,hn⟩))
  have hZero : P.taggedValuesLaw (Instance.taggedVoidEvent s)=0 := by
    apply (measure_eq_zero_iff_ae_notMem).mpr
    filter_upwards [hV] with z hz hNone
    exact hNone ⟨0,hn⟩ (Or.inl ((lt_of_not_ge hs).trans_le hz))
  have hG : P.taggedVoidProbability s=0 := by
    rw [← P.taggedVoidEvent_probability s,Measure.real,hZero,ENNReal.toReal_zero]
  change 1-P.taggedVoidProbability s≤1/128 at hq
  rw [hG] at hq
  norm_num at hq

/-- On every nonnegative raw sample array in the joint event, the
positive-scale branch lies in the bounded learner's mean class. -/
theorem goodPilot_positive_scale {n m : ℕ} (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) (hp : p∈goodPilot P hn hm)
    (hy : ∀ i r, 0≤p.1 i r) :
    let t := outerCutoff m hm p
    let s := ofLex (scaleTagged hn hm p)
    let B : ℝ≥0 := ⟨s.1,scaleTagged_nonnegative hn hm p hy⟩
    (P.retainedAtTag t).positiveCount≤2*Real.log (m:ℝ) ∧
      (0<s.1 →
        1/65536≤((P.retainedAtTag t).cap (Instance.sharedPilotCap B)).expectedMaximum/(Instance.sharedPilotCap B:ℝ) ∧
        ((P.retainedAtTag t).cap (Instance.sharedPilotCap B)).expectedMaximum/(Instance.sharedPilotCap B:ℝ)≤1/64 ∧
        (Instance.sharedPilotCap B:ℝ)≤65536*((P.retainedAtTag t).cap (Instance.sharedPilotCap B)).expectedMaximum) := by
  dsimp only
  refine ⟨hp.1,?_⟩
  exact P.retained_sharedPilot_scale hP _ _ (cutoff_le_scale hn hm p)
    (scaleTagged_nonnegative hn hm p hy) ((scaleGood_iff P hn hm p).mp hp.2)

/-- The no-positive-scale branch keeps a fraction `1-2p₀` of the
retained expected maximum. -/
theorem goodPilot_zero_scale {n m : ℕ} (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) (hp : p∈goodPilot P hn hm)
    (hB : (ofLex (scaleTagged hn hm p)).1=0) :
    (127/128:ℝ)*(P.retainedAtTag (outerCutoff m hm p)).expectedMaximum≤
      (firstPositivePolicy n).expectedReward (P.retainedAtTag (outerCutoff m hm p)) := by
  have hq := ((scaleGood_iff P hn hm p).mp hp.2).2
  have hs : 0≤(ofLex (scaleTagged hn hm p)).1 := by rw [hB]
  have hT := (P.retained_scale_tail_bounds (outerCutoff m hm p) (ofLex (scaleTagged hn hm p))
    (cutoff_le_scale hn hm p) hs).1.trans hq
  rw [hB] at hT
  exact Instance.firstPositivePolicy_sharedPilot_reward _ (P.retainedAtTag_integrable_maximum hP _) hT

end ProphetSecretary.Statistics.SharedPilot
