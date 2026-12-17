import ProphetSecretary.FixedHorizon.ValidationOutcome

/-! # From the executed online policy to the validation integral -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

def split (ω : World n (Reservoir n (2*m) × Seed n m T S)) : Raw n m T S × World n S :=
  ((unpack ω.2.2).1, ω.1,ω.2.1,(unpack ω.2.2).2)

lemma split_mp (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν] :
    MeasurePreserving (split (m:=m)) (P.worldLaw ((P.reservoirLaw (2*m)).prod (seedLaw νT ν n m)))
      ((rawLaw P νT ν m).prod (P.worldLaw ν)) := by
  let X := P.valuesLaw
  let U := Instance.clocksLaw n
  let O := rawLaw P νT ν m
  have h0 := (MeasurePreserving.id X).prod ((MeasurePreserving.id U).prod (unpack_mp (m:=m) P νT ν))
  have h1 := (measurePreserving_prodAssoc X U (O.prod ν)).symm MeasurableEquiv.prodAssoc
  have h2 := (measurePreserving_prodAssoc (X.prod U) O ν).symm MeasurableEquiv.prodAssoc
  have h3 := (Measure.measurePreserving_swap (μ:=X.prod U) (ν:=O)).prod (MeasurePreserving.id ν)
  have h4 := measurePreserving_prodAssoc O (X.prod U) ν
  have h5 := (MeasurePreserving.id O).prod (measurePreserving_prodAssoc X U ν)
  exact h5.comp (h4.comp (h3.comp (h2.comp (h1.comp h0))))

def index (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (w : Raw n m T S) : Fin (J+1) :=
  discreteSelectedPolicyIndex (categories F w.1 w.2.2) (target (w.1,w.2.1))

lemma index_measurable (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target) : Measurable (index F target) := by
  have h := (measurable_discreteSelectedPolicyIndex (J:=J) (m:=m)).comp
    ((measurable_categories F hF (Ω:=Raw n m T S) (q:=Prod.fst) measurable_fst
       measurable_snd.snd).prodMk (ht.comp (measurable_fst.prodMk measurable_snd.fst)))
  convert h using 1
  funext w
  rfl

section
variable (P : Instance n) (νT : Measure T) (ν : Measure S) [IsProbabilityMeasure νT]
  [IsProbabilityMeasure ν] (F : Family n m J S) (target : Reservoir n m × T → ℝ)
  (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target)
local notation "L" => learner F target hF ht νT ν
local notation "D" => Raw n m T S
local notation "O" => rawLaw P νT ν m

private theorem reduce_integral
    (f : World n (Reservoir n (2*m) × Seed n m T S) → ℝ)
    (hf : Integrable f (P.worldLaw ((P.reservoirLaw (2*m)).prod (seedLaw νT ν n m))))
    (g : D × World n S → ℝ) (hg : Measurable g)
    (he : ∀ ω, f ω = g (split ω)) :
    (∫ ω, f ω ∂P.worldLaw ((P.reservoirLaw (2*m)).prod (seedLaw νT ν n m))) =
    (∫ w, ∫ ω, g (erase w,ω) ∂P.worldLaw ν ∂law P νT ν m) := by
  have h := split_mp (m:=m) P νT ν
  have hi : Integrable g ((O).prod (P.worldLaw ν)) := by
    rw [← h.map_eq,integrable_map_measure hg.aestronglyMeasurable h.measurable.aemeasurable]
    exact hf.congr (Eventually.of_forall he)
  have hraw : Measurable (fun w : D => ∫ ω, g (w,ω) ∂P.worldLaw ν) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν:=P.worldLaw ν)).measurable
  calc
    _ = ∫ ω, (g ∘ split) ω ∂P.worldLaw ((P.reservoirLaw (2*m)).prod (seedLaw νT ν n m)) :=
        integral_congr_ae (Eventually.of_forall he)
    _ = ∫ p, g p ∂(O).prod (P.worldLaw ν) := h.hasLaw.integral_comp hg.aestronglyMeasurable
    _ = ∫ w, ∫ ω, g (w,ω) ∂P.worldLaw ν ∂O := integral_prod _ hi
    _ = _ := ((erase_mp (m:=m) P νT ν).hasLaw.integral_comp hraw.aestronglyMeasurable).symm

private lemma outcomes (ω : World n (Reservoir n (2*m) × Seed n m T S)) :
    let w := split ω
    let π := F (index F target w.1)
    let r := (w.1.1,w.2.2.2)
    (L).policy.reward ω.2.2 Finset.univ ω.1 ω.2.1 = π.reward r Finset.univ w.2.1 w.2.2.1 ∧
    (L).policy.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 =
      π.stoppingTime r Finset.univ w.2.1 w.2.2.1 := by
  apply Policy.outcomes_eq_of_actions_eq
  intro i
  exact learner_decide F target hF ht νT ν ω.2.2.1 ω.2.2.2 (ω.2.1 i) i (ω.1 i)
    (history Finset.univ ω.1 ω.2.1 (ω.2.1 i))

private def rawReward (p : D × World n S) : ℝ :=
  (F (index F target p.1)).reward (p.1.1,p.2.2.2) Finset.univ p.2.1 p.2.2.1

include ht hF in
private lemma rawReward_measurable : Measurable (rawReward F target) := by
  have h : Measurable (fun p : (D × World n S) × Fin (J+1) =>
      (F p.2).reward (p.1.1.1,p.1.2.2.2) Finset.univ p.1.2.1 p.1.2.2.1) := by
    apply measurable_from_prod_countable_left
    intro j
    exact (F j).measurable_reward (hF j) (by fun_prop) (fun _ => by fun_prop)
      (fun _ => by fun_prop) Finset.univ
  have hm := h.comp (measurable_id.prodMk
    ((index_measurable F target hF ht).comp (measurable_fst :
      Measurable (Prod.fst : D × World n S → D))))
  convert hm using 1
  funext w
  rfl

omit [MeasurableSpace T] [IsProbabilityMeasure ν] in
private lemma rawReward_eq (w : Offline n m T S) :
    (∫ ω, rawReward F target (erase w,ω) ∂P.worldLaw ν) =
    reward P ν F w.1 (selected F target w) := by
  have hw : index F target (erase w) = selected F target w := rfl
  unfold rawReward reward
  dsimp only
  rw [hw]
  rfl

private lemma rawReward_execute (ω : World n (Reservoir n (2*m) × Seed n m T S)) :
    (L).policy.reward ω.2.2 Finset.univ ω.1 ω.2.1 = rawReward F target (split ω) :=
  (outcomes νT ν F target hF ht ω).1

private lemma rawReward_integral (hP : Integrable Instance.maximum P.valuesLaw) :
    (∫ ω : World n (Reservoir n (2*m) × Seed n m T S),
      (L).policy.reward ω.2.2 Finset.univ ω.1 ω.2.1
      ∂P.worldLaw ((P.reservoirLaw (2*m)).prod (seedLaw νT ν n m))) =
      (∫ w, ∫ ω, rawReward F target (erase w,ω) ∂P.worldLaw ν ∂law P νT ν m) := by
  apply reduce_integral P νT ν
  · exact ((L).randomizedPolicy P).integrable_realizedReward P hP
  · exact rawReward_measurable F target hF ht
  · exact rawReward_execute νT ν F target hF ht

theorem learner_reward (hP : Integrable Instance.maximum P.valuesLaw) :
    (L).expectedReward P =
    ∫ w, reward P ν F w.1 (selected F target w) ∂law P νT ν m := by
  refine (rawReward_integral P νT ν F target hF ht hP).trans ?_
  exact integral_congr_ae (Eventually.of_forall (rawReward_eq P ν F target))

set_option maxHeartbeats 1000000 in
theorem learner_reach (i : Fin n) :
    (L).reachProbability P i =
    ∫ w, reach P ν F w.1 (selected F target w) i ∂law P νT ν m := by
  let g := fun p : D × World n S =>
    (F (index F target p.1)).reachIndicator (p.1.1,p.2.2.2) p.2.1 p.2.2.1 i
  have h : Measurable (fun p : (D × World n S) × Fin (J+1) =>
      (F p.2).reachIndicator (p.1.1.1,p.1.2.2.2) p.1.2.1 p.1.2.2.1 i) := by
    apply measurable_from_prod_countable_left
    intro j
    exact (F j).measurable_reachIndicator (hF j) (by fun_prop) (fun _ => by fun_prop)
      (fun _ => by fun_prop) i
  have hg : Measurable g := h.comp (measurable_id.prodMk
    ((index_measurable F target hF ht).comp measurable_fst))
  rw [Learner.reachProbability, Policy.reachProbability_eq_integral_indicator _ (L).policy_isMeasurable]
  apply reduce_integral P νT ν _
    ((L).policy.integrable_reachIndicator (L).policy_isMeasurable P
      ((P.reservoirLaw (2*m)).prod (L).seedLaw) i) g hg
  intro ω
  let p := split ω
  have ht' := (outcomes νT ν F target hF ht ω).2
  change (L).policy.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 =
    (F (index F target p.1)).stoppingTime (p.1.1,p.2.2.2) Finset.univ p.2.1 p.2.2.1 at ht'
  change (if ω.2.1 i ≤ (L).policy.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 then (1:ℝ) else 0) =
    if p.2.2.1 i ≤ (F (index F target p.1)).stoppingTime (p.1.1,p.2.2.2) Finset.univ p.2.1 p.2.2.1 then 1 else 0
  rw [ht']
  rfl

end

end

end ProphetSecretary.FixedHorizon.Validation
