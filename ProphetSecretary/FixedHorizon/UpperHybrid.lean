import ProphetSecretary.FixedHorizon.UpperPending
import ProphetSecretary.Reach.FiniteReach
import ProphetSecretary.Model.CappedThresholdFamily

/-!
# The count-dependent online policy

The history visible after the split time determines the count, including zero
observations. The branch is chosen with one fresh independent uniform. Both full
and suppressed executions reduce pathwise to the corresponding forced branch.
-/

open MeasureTheory Set ProbabilityTheory
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ} {Seed : Type*}

private def encodeObservation : Option (ℝ × ℝ) → Unit ⊕ (ℝ × ℝ) :=
  fun o => match o with | none => Sum.inl () | some x => Sum.inr x

def earlyObservation (s : ℝ) (o : Option (ℝ × ℝ)) : ℝ :=
  o.elim 0 (fun x => early s x.1)

lemma earlyObservation_measurable (s : ℝ) : Measurable (earlyObservation s) := by
  have hm : Measurable encodeObservation := Measurable.of_comap_le le_rfl
  have hf : Measurable (Sum.elim (fun _ : Unit => (0 : ℝ))
      (fun x : ℝ × ℝ => early s x.1)) :=
    measurable_const.sumElim ((early_measurable s).comp measurable_fst)
  convert hf.comp hm using 1
  funext o
  cases o <;> rfl

def countAtSplit (s : ℝ) (H : History n) : ℝ :=
  (∑ j, (1 - earlyObservation s (H j))) - (n : ℝ) * (1 - s)

lemma measurable_countAtSplit (s : ℝ) : Measurable (countAtSplit (n := n) s) := by
  unfold countAtSplit
  exact (Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.sub ((earlyObservation_measurable s).comp (measurable_pi_apply j))).sub
      measurable_const

def countForSet (s : ℝ) (D : Finset (Fin n)) (u : Fin n → ℝ) : ℝ :=
  (∑ j, (1 - if j ∈ D then early s (u j) else 0)) - (n : ℝ) * (1 - s)

lemma countAtSplit_history {s t : ℝ} (hst : s < t)
    (D : Finset (Fin n)) (x u : Fin n → ℝ) :
    countAtSplit s (history D x u t) = countForSet s D u := by
  unfold countAtSplit countForSet
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ D
  · by_cases ht : u j < t
    · simp [history, hj, ht, earlyObservation]
    · have hs : ¬u j ≤ s := fun h => ht (lt_of_le_of_lt h hst)
      simp [history, hj, ht, earlyObservation, early, hs]
  · simp [history, hj, earlyObservation]

lemma countForSet_univ (s : ℝ) (u : Fin n → ℝ) :
    countForSet s Finset.univ u = centeredCount s u := by
  simp [countForSet, centeredCount]

lemma countForSet_pending (s : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    countForSet s (Finset.univ.erase i) u = centeredCount s u + early s (u i) := by
  unfold countForSet centeredCount
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j => 1 - early s (u j)) (Finset.mem_univ i)]
  have hEq : (∑ j ∈ Finset.univ.erase i,
      (1 - if j ∈ Finset.univ.erase i then early s (u j) else 0)) =
      ∑ j ∈ Finset.univ.erase i, (1 - early s (u j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos hj]
  rw [hEq, if_neg (Finset.notMem_erase _ _)]
  ring

/-- Before the split both branches agree, so the policy only reads the count
once all arrivals at or before s are in the observed history. -/
def hybrid (s width : ℝ) (hi lo : Policy Seed n) : Policy (Seed × ℝ) n where
  decide r t j x H :=
    if t ≤ s then lo.decide r.1 t j x H
    else if r.2 ≤ plusProbability width (countAtSplit s H)
    then hi.decide r.1 t j x H else lo.decide r.1 t j x H

def agreeThrough (s : ℝ) (hi lo : Policy Seed n) : Prop :=
  ∀ r t j x H, t ≤ s → hi.decide r t j x H = lo.decide r t j x H

lemma hybrid_measurable [MeasurableSpace Seed] (s width : ℝ)
    {hi lo : Policy Seed n} (hhi : hi.IsMeasurable) (hlo : lo.IsMeasurable) :
    (hybrid s width hi lo).IsMeasurable := by
  let Ω := (Seed × ℝ) × (ℝ × Fin n × ℝ × History n)
  have hinput : Measurable (fun z : Ω => (z.1.1, z.2)) := by fun_prop
  have hH : Measurable (fun z : Ω => z.2.2.2.2) := by fun_prop
  have hr : Measurable (fun z : Ω => z.1.2) := by fun_prop
  have ht : Measurable (fun z : Ω => z.2.1) := by fun_prop
  have hp := (plusProbability_measurable width).comp ((measurable_countAtSplit s).comp hH)
  exact Measurable.ite (measurableSet_le ht measurable_const) (hlo.comp hinput)
    (Measurable.ite (measurableSet_le hr hp) (hhi.comp hinput) (hlo.comp hinput))

lemma hybrid_stop {s : ℝ} (width : ℝ) {hi lo : Policy Seed n}
    (hstart : agreeThrough s hi lo)
    (r : Seed) (coin : ℝ) (D : Finset (Fin n)) (x u : Fin n → ℝ) :
    (hybrid s width hi lo).stoppingTime (r,coin) D x u =
      if coin ≤ plusProbability width (countForSet s D u)
      then hi.stoppingTime r D x u else lo.stoppingTime r D x u := by
  have hact (j : Fin n) :
      (hybrid s width hi lo).action (r,coin) D x u j =
        if coin ≤ plusProbability width (countForSet s D u)
        then hi.action r D x u j else lo.action r D x u j := by
    by_cases h : u j ≤ s
    · simp only [Policy.action, hybrid, if_pos h, hstart r (u j) j (x j) _ h, ite_self]
    · simp only [Policy.action, hybrid, if_neg h, countAtSplit_history (lt_of_not_ge h)]
  by_cases hp : coin ≤ plusProbability width (countForSet s D u)
  · rw [if_pos hp]
    have ha : (hybrid s width hi lo).accepted (r,coin) D x u = hi.accepted r D x u := by
      ext j
      simp only [Policy.mem_accepted, hact, if_pos hp]
    unfold Policy.stoppingTime Policy.stopTimes
    simp only [ha]
  · rw [if_neg hp]
    have ha : (hybrid s width hi lo).accepted (r,coin) D x u = lo.accepted r D x u := by
      ext j
      simp only [Policy.mem_accepted, hact, if_neg hp]
    unfold Policy.stoppingTime Policy.stopTimes
    simp only [ha]

lemma coin_integral {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    (∫ t, (if t ≤ p then a else b) ∂Instance.uniformClock) = branchAverage p a b := by
  have heq : (fun t => if t ≤ p then a else b) = fun t => early p t * (a-b) + b := by
    funext t
    unfold early
    split <;> ring
  have hI : Integrable (early p) Instance.uniformClock :=
    Reach.integrable_of_ae_unit _ (early_measurable p).aestronglyMeasurable
      (Filter.Eventually.of_forall (early_mem p))
  rw [heq, integral_add (hI.mul_const _) (integrable_const _), integral_mul_const,
    early_integral hp, integral_const, probReal_univ, one_smul]
  unfold branchAverage
  ring

variable [MeasurableSpace Seed]

def appendCoin (ω : World n Seed × ℝ) : World n (Seed × ℝ) :=
  (ω.1.1, ω.1.2.1, ω.1.2.2, ω.2)

lemma appendCoin_preserving (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν] :
    MeasurePreserving appendCoin ((P.worldLaw ν).prod Instance.uniformClock)
      (P.worldLaw (ν.prod Instance.uniformClock)) := by
  have h1 := measurePreserving_prodAssoc P.valuesLaw ((Instance.clocksLaw n).prod ν)
    Instance.uniformClock
  have h2 := (MeasurePreserving.id P.valuesLaw).prod
    (measurePreserving_prodAssoc (Instance.clocksLaw n) ν Instance.uniformClock)
  exact h2.comp h1

theorem hybrid_mean_on (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {s : ℝ} (width : ℝ) {hi lo : Policy Seed n}
    (hhi : hi.IsMeasurable) (hlo : lo.IsMeasurable) (hstart : agreeThrough s hi lo)
    (D : Finset (Fin n)) :
    (∫ ω : World n (Seed × ℝ), (hybrid s width hi lo).stoppingTime ω.2.2 D ω.1 ω.2.1
      ∂P.worldLaw (ν.prod Instance.uniformClock)) =
    ∫ ω : World n Seed, branchAverage (plusProbability width (countForSet s D ω.2.1))
      (hi.stoppingTime ω.2.2 D ω.1 ω.2.1) (lo.stoppingTime ω.2.2 D ω.1 ω.2.1)
        ∂P.worldLaw ν := by
  let π := hybrid s width hi lo
  let F := fun ω : World n (Seed × ℝ) => π.stoppingTime ω.2.2 D ω.1 ω.2.1
  have hm : π.IsMeasurable := hybrid_measurable s width hhi hlo
  have hmap := appendCoin_preserving P ν
  have hI : Integrable F (P.worldLaw (ν.prod Instance.uniformClock)) :=
    P.integrable_worldTime _ π hm D
  have hF : Measurable F := π.measurable_worldTime hm D
  have he := integral_map (μ := (P.worldLaw ν).prod Instance.uniformClock)
    hmap.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hmap.map_eq] at he
  refine he.trans ?_
  refine (integral_prod _ (hmap.integrable_comp_of_integrable hI)).trans ?_
  apply integral_congr_ae
  filter_upwards [] with ω
  change (∫ t, (hybrid s width hi lo).stoppingTime (ω.2.2,t) D ω.1 ω.2.1
    ∂Instance.uniformClock) = _
  simp_rw [hybrid_stop width hstart]
  have hp := plusProbability_mem width (countForSet s D ω.2.1)
  exact coin_integral ⟨by linarith [hp.1], by linarith [hp.2]⟩ _ _

/-- The two integrals in the count comparison are respectively actual
reach and actual mean duration of the executable online rule. -/
theorem hybrid_reach_gain (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (i : Fin n) {hi lo : Policy Seed n} (hhi : hi.IsMeasurable) (hlo : lo.IsMeasurable)
    {s width : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : 8 ≤ width)
    (hstart : agreeThrough s hi lo)
    (hord : ∀ᵐ ω ∂P.worldLaw ν, stop lo ω ≤ stop hi ω)
    (hhiDom : ∀ᵐ ω ∂P.worldLaw ν, stop hi ω ≤ pending hi i ω)
    (hloDom : ∀ᵐ ω ∂P.worldLaw ν, stop lo ω ≤ pending lo i ω) :
    s * (∫ ω, stop hi ω - stop lo ω ∂P.worldLaw ν) -
      (∫ ω : World n Seed, (if |centeredCount s ω.2.1| ≤ width / 8 then (0 : ℝ) else 1) *
        (stop hi ω - stop lo ω) ∂P.worldLaw ν) ≤
    width * ((hybrid s width hi lo).reachProbability P (ν.prod Instance.uniformClock) i -
      (hybrid s width hi lo).meanDuration P (ν.prod Instance.uniformClock)) := by
  rw [Policy.reachProbability_eq_mean_pending _ (hybrid_measurable s width hhi hlo)]
  unfold Policy.pendingTime Policy.meanDuration
  rw [hybrid_mean_on P ν width hhi hlo hstart, hybrid_mean_on P ν width hhi hlo hstart]
  simp_rw [countForSet_pending, countForSet_univ]
  exact count_reach_world P ν i hi lo hhi hlo hs hw hord hhiDom hloDom

end

end ProphetSecretary.FixedHorizon
