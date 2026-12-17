import ProphetSecretary.Statistics.DiscreteGridPreparation
import ProphetSecretary.Probability.BoundedPreparationCoupling
import Mathlib.Probability.HasLaw

/-! # Statistical cost of validation grid collisions -/

set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed]

section RawLaw
variable (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
  [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
local notation "D" => Reservoir n (2*m) × DiscreteRawInput n m J TSeed PSeed
local notation "O" => Measure.prod (Instance.reservoirLaw P (2*m)) (discreteRawInputLaw (n:=n) (m:=m) (J:=J) νT νP)

lemma discreteRaw_validationClocks_measurePreserving (l : Fin m) :
    MeasurePreserving (fun p : D => (p.2.2.1 l).1) O (Instance.clocksLaw n) :=
  measurePreserving_fst.comp ((measurePreserving_eval _ l).comp
    (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)))

lemma discreteRaw_validationUniform_measurePreserving (l : Fin m) :
    MeasurePreserving (fun p : D => (p.2.2.1 l).2.2) O Instance.uniformClock :=
  measurePreserving_snd.comp (measurePreserving_snd.comp ((measurePreserving_eval _ l).comp
    (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd))))

lemma discreteRaw_validation_regular : ∀ᵐ p : D ∂O,∀ l : Fin m,
    (∀ i,(p.2.2.1 l).1 i∈Ico (0:ℝ) 1) ∧ (p.2.2.1 l).2.2∈Ioc (0:ℝ) 1 := by
  have hClock : ∀ᵐ u ∂Instance.clocksLaw n,∀ i,u i∈Ico (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    have h := (measurePreserving_eval (fun _ : Fin n => Instance.uniformClock) i).quasiMeasurePreserving
    have hUnit : ∀ᵐ t ∂Instance.uniformClock,t∈Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [h.ae hUnit,h.ae (Instance.uniformClock.ae_ne 1)] with u hu hne
    exact ⟨hu.1,lt_of_le_of_ne hu.2 hne⟩
  have hU : ∀ᵐ u ∂Instance.uniformClock,u∈Ioc (0:ℝ) 1 := by
    have hUnit : ∀ᵐ t ∂Instance.uniformClock,t∈Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [hUnit,Instance.uniformClock.ae_ne 0] with u hu hne
    exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hne),hu.2⟩
  apply ae_all_iff.mpr
  intro l
  exact ((discreteRaw_validationClocks_measurePreserving P νT νP l).quasiMeasurePreserving.ae hClock).and
    ((discreteRaw_validationUniform_measurePreserving P νT νP l).quasiMeasurePreserving.ae hU)

noncomputable def discreteRawCollisionEvent (N : ℕ) (hN : 0<N) : Set D :=
  {p | ∃ l : Fin m,¬Function.Injective (fun i => uniformGridIndex N hN ((p.2.2.1 l).1 i))}

include P νT νP in
lemma measurableSet_discreteRawCollisionEvent (N : ℕ) (hN : 0<N) :
    MeasurableSet (discreteRawCollisionEvent (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed) N hN) := by
  let B : Set (Fin n → Fin N) := {u | ¬Function.Injective u}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hEach (l : Fin m) : Measurable (fun p : D => fun i => uniformGridIndex N hN ((p.2.2.1 l).1 i)) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_uniformGridIndex N hN).comp
      ((measurable_pi_apply i).comp (discreteRaw_validationClocks_measurePreserving P νT νP l).measurable)
  have h := MeasurableSet.iUnion (fun l => hB.preimage (hEach l))
  convert h using 1
  ext p
  simp only [discreteRawCollisionEvent,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_preimage,B]

lemma discreteRawCollisionEvent_probability (N : ℕ) (hN : 0<N) :
    (O).real (discreteRawCollisionEvent (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed) N hN)≤
      (m:ℝ)*(((n:ℝ)*((n:ℝ)-1))/(2*(N:ℝ))) := by
  let B : Set (Fin n → ℝ) := {u | ¬Function.Injective (fun i => uniformGridIndex N hN (u i))}
  have hB : MeasurableSet B :=
    ((Set.to_countable {u : Fin n → Fin N | ¬Function.Injective u}).measurableSet).preimage
      (measurable_pi_lambda _ (fun i => (measurable_uniformGridIndex N hN).comp (measurable_pi_apply i)))
  have hEach (l : Fin m) : (O).real ((fun p : D => (p.2.2.1 l).1) ⁻¹' B)≤
      ((n:ℝ)*((n:ℝ)-1))/(2*(N:ℝ)) :=
    ((discreteRaw_validationClocks_measurePreserving P νT νP l).hasLaw.measureReal_eq hB).le.trans
      (roundedUniform_collision_probability n N hN)
  have hE : discreteRawCollisionEvent (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed) N hN=
      ⋃ l : Fin m,(fun p : D => (p.2.2.1 l).1) ⁻¹' B := by ext p; simp [discreteRawCollisionEvent,B]
  rw [hE]
  calc
    _ ≤ ∑ l : Fin m,(O).real ((fun p : D => (p.2.2.1 l).1) ⁻¹' B) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _l : Fin m,((n:ℝ)*((n:ℝ)-1))/(2*(N:ℝ)) := Finset.sum_le_sum (fun l _ => hEach l)
    _ = _ := by simp [nsmul_eq_mul]

end RawLaw

/-- A fresh bounded statistic of the selected policy is changed only by
validation collisions. The law on the right is the actual finite-grid input law. -/
theorem discreteGrid_preparation_observable_loss [NeZero m]
    (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP]
    {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi) (hhi : hi≤1/4) (N : ℕ) (hN : 0<N)
    (T : DiscreteTargetEstimator n m TSeed) (E : ContinuationEstimator n m PSeed)
    (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => T p.1 p.2.1 p.2.2))
    (hE : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      E p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (F : DiscretePreparation n m J → ℝ) (hF : Measurable F) (hRange : ∀ a,F a∈Icc (0:ℝ) 1) :
    (∫ d,F (discreteReportedPrepare (terminalClockReport (uniformGridRound N hN)) lo hi T
      (discreteClockEstimate (uniformGridRound N hN) E) d) ∂discreteOfflineDataLaw P νT νP)-
      (m:ℝ)*(((n:ℝ)*((n:ℝ)-1))/(2*(N:ℝ)))≤
    ∫ p,F (prepareRankDiscreteCalibration lo hi T E p)
      ∂(P.reservoirLaw (2*m)).prod (discreteRankInputLaw νT νP N hN) := by
  let O := (P.reservoirLaw (2*m)).prod (discreteRawInputLaw (n:=n) (m:=m) (J:=J) νT νP)
  let A := discreteReportedPrepare (J:=J) (PSeed:=PSeed) (terminalClockReport (uniformGridRound N hN)) lo hi T
    (discreteClockEstimate (uniformGridRound N hN) E)
  let B := prepareRankDiscreteCalibration (J:=J) lo hi T E
  let rawGrid := fun p : Reservoir n (2*m) × DiscreteRawInput n m J TSeed PSeed => (p.1,discreteRawToGrid N hN p.2)
  have hRaw := discreteRawOffline_measurePreserving (m:=m) (J:=J) P νT νP
  have hGrid := discreteRawToGrid_training_measurePreserving (m:=m) (J:=J) P νT νP N hN
  have hC := measurable_discreteClockEstimate (measurable_uniformGridRound N hN) E hE
  have hA := measurable_discreteReportedPrepare (J:=J) (terminalClockReport (uniformGridRound N hN))
    (measurable_terminalClockReport (measurable_uniformGridRound N hN)) lo hi T _ hT hC
  have hB := measurable_prepareRankDiscreteCalibration (J:=J) lo hi T E hT hE
  let Bad := discreteRawCollisionEvent (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed) N hN
  have hBad := measurableSet_discreteRawCollisionEvent (m:=m) (J:=J) P νT νP N hN
  have hAgree : ∀ᵐ p ∂O,p∉Bad → A (discreteRawOffline p)=B (rawGrid p) := by
    filter_upwards [discreteRaw_validation_regular (m:=m) (J:=J) P νT νP] with p hp hGood
    have hDistinct (l : Fin m) : Function.Injective (fun i => uniformGridIndex N hN ((p.2.2.1 l).1 i)) := by
      by_contra h
      exact hGood ⟨l,h⟩
    exact (prepareRankDiscreteCalibration_eq_reported hlo hlh hhi N hN T E p hDistinct
      (fun l => (hp l).1) (fun l => (hp l).2)).symm
  have hLoss := integral_observable_loss_of_ae_agree_off_event O
    (fun p => A (discreteRawOffline p)) (fun p => B (rawGrid p))
    (hA.comp hRaw.measurable) (hB.comp hGrid.measurable) F hF hRange Bad hBad hAgree
  have hProb := discreteRawCollisionEvent_probability (m:=m) (J:=J) P νT νP N hN
  have hLeft : (∫ p,F (A (discreteRawOffline p)) ∂O)=
      ∫ d,F (A d) ∂discreteOfflineDataLaw P νT νP :=
    hRaw.hasLaw.integral_comp (hF.comp hA).aestronglyMeasurable
  have hRight : (∫ p,F (B (rawGrid p)) ∂O)=
      ∫ p,F (B p) ∂(P.reservoirLaw (2*m)).prod (discreteRankInputLaw νT νP N hN) :=
    hGrid.hasLaw.integral_comp (hF.comp hB).aestronglyMeasurable
  rw [hLeft,hRight] at hLoss
  linarith only [hLoss,hProb]

end ProphetSecretary.Statistics.Calibration
