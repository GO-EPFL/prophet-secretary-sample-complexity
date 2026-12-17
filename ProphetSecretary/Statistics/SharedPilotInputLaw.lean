import ProphetSecretary.Statistics.SharedPilotLearner
import ProphetSecretary.Probability.ProductRegrouping
import ProphetSecretary.Statistics.OuterTransformedTraining
import ProphetSecretary.Model.NormalizedCapLift

/-!
# Independence and transformed training for the shared pilot

Regrouping the actual product law separates the common pilot from all
fresh observations and the independent seed of the bounded learner.
-/

open MeasureTheory
open scoped Classical NNReal
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ}

noncomputable def inputLaw (P : Instance n) (m : ℕ) (L : Learner n (2*m)) : Measure (Input m L) :=
  (P.reservoirLaw (sampleBudget m)).prod (seedLaw m L)

abbrev IndependentInputs (m : ℕ) (L : Learner n (2*m)) :=
  (Reservoir n m × (Fin m → Fin n → ℝ)) ×
    ((Reservoir n (2*m) × (Fin (2*m) → Fin n → ℝ)) × ((Fin n → ℝ) × L.Seed))

noncomputable def independentInputs (L : Learner n (2*m)) (p : Input m L) : IndependentInputs m L :=
  (pilotInput L p,(((trainingBlocks n m p.1).2,p.2.2.1),(onlineTags L p,innerSeed L p)))

noncomputable def independentInputsLaw (P : Instance n) (m : ℕ) (L : Learner n (2*m)) :
    Measure (IndependentInputs m L) :=
  (outerCutoffDataLaw P m).prod
    (((P.reservoirLaw (2*m)).prod (outerTagRowsLaw n (2*m))).prod ((Instance.clocksLaw n).prod L.seedLaw))

/-- The common pilot is independent of both fresh training blocks and
all subsequent auxiliary randomness. -/
theorem independentInputs_measurePreserving (P : Instance n) (m : ℕ) (L : Learner n (2*m)) :
    MeasurePreserving (independentInputs L) (inputLaw P m L) (independentInputsLaw P m L) := by
  let μ0 := P.reservoirLaw m
  let μ2 := P.reservoirLaw (2*m)
  let ν0 := outerTagRowsLaw n m
  let ν2 := outerTagRowsLaw n (2*m)
  let ν3 := (Instance.clocksLaw n).prod L.seedLaw
  have h0 := (trainingBlocks_measurePreserving P m).prod (MeasurePreserving.id (seedLaw m L))
  have h1 := productPairShuffle_measurePreserving μ0 μ2 ν0 (ν2.prod ν3)
  have h2 := (MeasurePreserving.id (μ0.prod ν0)).prod
    ((measurePreserving_prodAssoc μ2 ν2 ν3).symm
      (MeasurableEquiv.prodAssoc : ((Reservoir n (2*m) × (Fin (2*m) → Fin n → ℝ)) × ((Fin n → ℝ) × L.Seed)) ≃ᵐ
        (Reservoir n (2*m) × ((Fin (2*m) → Fin n → ℝ) × ((Fin n → ℝ) × L.Seed)))))
  exact h2.comp (h1.comp h0)

noncomputable def transformedInstance (P : Instance n) (t : ℝ × ℝ) (H : ℝ) : Instance n :=
  (P.retainedAtTag t).mapValues (fun _ => unitDisplay H)
    (fun _ => measurable_unitDisplay.comp (measurable_const.prodMk measurable_id))
    (fun _ => Filter.Eventually.of_forall fun _ => le_max_left _ _)

lemma transformedInstance_bounded (P : Instance n) (t : ℝ × ℝ) (H : ℝ) :
    ∀ i, ∀ᵐ x ∂(transformedInstance P t H).law i, x≤1 := by
  intro i
  apply (ae_map_iff (measurable_unitDisplay.comp (measurable_const.prodMk measurable_id)).aemeasurable measurableSet_Iic).mpr
  exact Filter.Eventually.of_forall fun _ => max_le (by norm_num) (min_le_left _ _)

noncomputable def transformedReservoir (t : ℝ × ℝ) (H : ℝ)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) : Reservoir n m :=
  fun i r => unitDisplay H (retainAboveTag t (p.1 i r,p.2 r i))

lemma measurable_transformedReservoir (q : ℕ) :
    Measurable (fun p : ((ℝ × ℝ) × ℝ) × (Reservoir n q × (Fin q → Fin n → ℝ)) =>
      transformedReservoir (n:=n) (m:=q) p.1.1 p.1.2 p.2) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro r
  have hV : Measurable (fun p : ((ℝ × ℝ) × ℝ) × (Reservoir n q × (Fin q → Fin n → ℝ)) => p.2.1 i r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hA : Measurable (fun p : ((ℝ × ℝ) × ℝ) × (Reservoir n q × (Fin q → Fin n → ℝ)) => p.2.2 r i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
  have hY := measurable_retainAboveTag.comp ((measurable_fst.comp measurable_fst).prodMk (hV.prodMk hA))
  simpa only [Function.comp_def,transformedReservoir] using
    measurable_unitDisplay.comp ((measurable_snd.comp measurable_fst).prodMk hY)


lemma transformedReservoir_measurePreserving (P : Instance n) (q : ℕ) (t : ℝ × ℝ) (H : ℝ) :
    MeasurePreserving (transformedReservoir (n:=n) (m:=q) t H)
      ((P.reservoirLaw q).prod (outerTagRowsLaw n q)) ((transformedInstance P t H).reservoirLaw q) := by
  let Q := transformedInstance P t H
  have hOne : MeasurePreserving (fun z : Fin n → ℝ × ℝ => fun i => unitDisplay H (retainAboveTag t (z i)))
      P.taggedValuesLaw Q.valuesLaw :=
    ((P.retainedAtTag t).mapValues_measurePreserving (fun _ => unitDisplay H)
      (fun _ => measurable_unitDisplay.comp (measurable_const.prodMk measurable_id))
      (fun _ => Filter.Eventually.of_forall fun _ => le_max_left _ _)).comp
        (P.taggedRetainedValues_measurePreserving t)
  have hAll : MeasurePreserving
      (fun a : Fin q → Fin n → ℝ × ℝ => fun r i => unitDisplay H (retainAboveTag t (a r i)))
      (Measure.pi (fun _ : Fin q => P.taggedValuesLaw)) (Measure.pi (fun _ : Fin q => Q.valuesLaw)) := by
    refine ⟨measurable_pi_lambda _ (fun r => hOne.measurable.comp (measurable_pi_apply r)),?_⟩
    rw [Measure.pi_map_pi (fun _ => hOne.measurable.aemeasurable)]
    simp only [hOne.map_eq]
  have hOut := (Q.reservoirCoordinates_symm_measurePreserving q).comp (outerRoundCoordinates_measurePreserving Q q)
  exact hOut.comp (hAll.comp (taggedTrainingRows_measurePreserving P q))

lemma unitDisplay_eq_cap (H : ℝ≥0) (hH : (0:ℝ)<H) {x : ℝ} (hx : 0≤x) :
    unitDisplay H x=(1/(H:ℝ))*capValue H x := by
  unfold unitDisplay capValue
  rw [max_eq_right (le_min (by norm_num) (div_nonneg hx hH.le))]
  by_cases h : x≤H
  · rw [min_eq_left h,min_eq_right ((div_le_one hH).mpr h)]
    ring
  · rw [min_eq_right (le_of_not_ge h),min_eq_left ((one_le_div hH).mpr (le_of_not_ge h))]
    field_simp

lemma transformedInstance_eq_scale_cap (P : Instance n) (t : ℝ × ℝ) (H : ℝ≥0) (hH : (0:ℝ)<H) :
    transformedInstance P t H=((P.retainedAtTag t).cap H).scale (1/(H:ℝ)) (by positivity) := by
  apply Instance.ext_law
  funext i
  change ((P.retainedAtTag t).law i).map (unitDisplay H)=
    (((P.retainedAtTag t).law i).map (capValue H)).map (fun x => (1/(H:ℝ))*x)
  rw [Measure.map_map (measurable_valueScale _) (measurable_capValue H)]
  apply Measure.map_congr
  filter_upwards [(P.retainedAtTag t).nonnegative i] with x hx
  exact unitDisplay_eq_cap H hH hx

lemma transformedInstance_expectedMaximum (P : Instance n) (t : ℝ × ℝ) (H : ℝ≥0) (hH : (0:ℝ)<H) :
    (transformedInstance P t H).expectedMaximum=((P.retainedAtTag t).cap H).expectedMaximum/(H:ℝ) := by
  rw [transformedInstance_eq_scale_cap P t H hH,Instance.scale_expectedMaximum]
  ring

lemma transformedInstance_positiveCount_le (P : Instance n) (t : ℝ × ℝ) {H : ℝ} (hH : 0<H) :
    (transformedInstance P t H).positiveCount≤(P.retainedAtTag t).positiveCount := by
  unfold Instance.positiveCount Instance.tailCount
  apply Finset.sum_le_sum
  intro i _
  change (((P.retainedAtTag t).law i).map (unitDisplay H)).real (Set.Ioi 0)≤_
  have hMeas : Measurable (unitDisplay H) := measurable_unitDisplay.comp (measurable_const.prodMk measurable_id)
  rw [map_measureReal_apply hMeas measurableSet_Ioi]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change 0<max 0 (min 1 (x/H)) at hx
  have hp : 0<x/H := by
    by_contra h
    have hm : min 1 (x/H)≤0 := (min_le_right _ _).trans (le_of_not_gt h)
    rw [max_eq_left hm] at hx
    exact lt_irrefl 0 hx
  exact (div_pos_iff.mp hp).elim (fun h => h.1) (fun h => (not_lt_of_ge hH.le h.2).elim)

end ProphetSecretary.Statistics.SharedPilot
