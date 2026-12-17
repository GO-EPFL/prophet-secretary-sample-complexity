import ProphetSecretary.FixedHorizon.UpperSelection
import ProphetSecretary.Model.ValueTransportStates
import ProphetSecretary.Reach.Robust

/-!
# Removing mass from the top of an individual distribution

The display map subtracts h precisely above the individual cutoff. It preserves
nonnegativity on nonnegative realizations when the cutoff exceeds h. The
prophet loses at most h times the maximum of the eligibility indicators.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def display (b : Fin n → ℝ) (h : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  x - h * eligible b i x

lemma display_measurable (b : Fin n → ℝ) (h : ℝ) (i : Fin n) :
    Measurable (display b h i) := measurable_id.sub ((measurable_eligible b i).const_mul h)

lemma display_nonneg (P : Instance n) {b : Fin n → ℝ} {h : ℝ} (hb : ∀ i, h ≤ b i) :
    ∀ i, ∀ᵐ x ∂P.law i, 0 ≤ display b h i x := by
  intro i
  filter_upwards [P.nonnegative i] with x hx
  unfold display eligible
  split_ifs with hxi
  · linarith [hb i]
  · simpa using hx

def shiftedRows (P : Instance n) (b : Fin n → ℝ) (h : ℝ) (hb : ∀ i, h ≤ b i) :
    Instance n :=
  P.mapValues (display b h) (display_measurable b h) (display_nonneg P hb)

lemma shift_integrable (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h) (hb : ∀ i, h ≤ b i) :
    Integrable Instance.maximum (shiftedRows P b h hb).valuesLaw := by
  apply P.mapValues_integrable_of_bounded_displacement hP _ _ _ (h := h)
  intro i
  filter_upwards [] with x
  unfold display eligible
  split_ifs <;> simp [hh, abs_of_nonneg hh]

lemma shift_order (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h) (hb : ∀ i, h ≤ b i) :
    (shiftedRows P b h hb).StopLossLE P := by
  intro i t
  have hD : Integrable (display b h i) (P.law i) := by
    apply (P.integrable_maximum_iff.mp hP i).mono' (display_measurable b h i).aestronglyMeasurable
    filter_upwards [display_nonneg P hb i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact sub_le_self _ (mul_nonneg hh (eligible_nonneg b i x))
  have hs := stopLoss_map_le (P.law i) (display b h i) id (display_measurable b h i)
    measurable_id hD (P.integrable_maximum_iff.mp hP i)
      (Filter.Eventually.of_forall fun x => sub_le_self x (mul_nonneg hh (eligible_nonneg b i x))) t
  rw [Measure.map_id] at hs
  exact hs

lemma shifted_prophet (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h) (hb : ∀ i, h ≤ b i) :
    P.expectedMaximum ≤ (shiftedRows P b h hb).expectedMaximum +
      h * (eligibilityInstance P b).expectedMaximum := by
  let f := fun x : Fin n → ℝ => fun i => display b h i (x i)
  let g := fun x : Fin n → ℝ => fun i => eligible b i (x i)
  have hf : MeasurePreserving f P.valuesLaw (shiftedRows P b h hb).valuesLaw :=
    P.mapValues_measurePreserving _ _ _
  have hg : MeasurePreserving g P.valuesLaw (eligibilityInstance P b).valuesLaw :=
    P.mapValues_measurePreserving _ _ _
  have hIf := hf.integrable_comp_of_integrable (shift_integrable P hP hh hb)
  have hIg := hg.integrable_comp_of_integrable
    ((eligibilityInstance P b).integrable_maximum_of_bounded (eligible_bound P b))
  have hle : ∀ x, Instance.maximum x ≤
      Instance.maximum (f x) + h * Instance.maximum (g x) := by
    intro x
    apply Instance.maximum_le _ (add_nonneg (Instance.maximum_nonnegative _)
      (mul_nonneg hh (Instance.maximum_nonnegative _)))
    intro i
    have h1 := Instance.le_maximum (f x) i
    have h2 := mul_le_mul_of_nonneg_left (Instance.le_maximum (g x) i) hh
    dsimp [f,g,display] at h1 h2 ⊢
    linarith only [h1,h2]
  have hi := integral_mono hP (hIf.add (hIg.const_mul h)) hle
  rw [integral_add' hIf (hIg.const_mul h), integral_const_mul] at hi
  have hf' := hf.hasLaw.integral_comp Instance.measurable_maximum.aestronglyMeasurable
  have hg' := hg.hasLaw.integral_comp Instance.measurable_maximum.aestronglyMeasurable
  rw [hf', hg'] at hi
  exact hi

lemma shift_reward (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h) (hb : ∀ i, h ≤ b i)
    (π : RandomizedPolicy n)
    (ha : acceptsAbove (π.pullbackValuesIndexed (display b h) (display_measurable b h)) P b) :
    let σ := π.pullbackValuesIndexed (display b h) (display_measurable b h)
    σ.expectedReward P = π.expectedReward (shiftedRows P b h hb) +
      h * ∑ i, σ.rule.reachProbability P σ.seedLaw i * rowMass P b i := by
  let σ := π.pullbackValuesIndexed (display b h) (display_measurable b h)
  let Q := shiftedRows P b h hb
  let μ := P.worldLaw π.seedLaw
  let f := transformWorld (Seed := π.Seed) (display b h)
  have hmap : MeasurePreserving f μ (Q.worldLaw π.seedLaw) :=
    P.transformWorld_measurePreserving (display b h) (display_measurable b h)
      (display_nonneg P hb) π.seedLaw
  have hi := hmap.integrable_comp_of_integrable
    (π.integrable_realizedReward Q (shift_integrable P hP hh hb))
  let R : π.World → ℝ := σ.realizedReward
  have hr : Integrable R μ := σ.integrable_realizedReward P hP
  have hp : R - (π.realizedReward ∘ f) =
      fun ω : π.World => σ.rule.mappedReward (fun i x => h * eligible b i x)
        ω.2.2 Finset.univ ω.1 ω.2.1 := by
    funext ω
    change σ.rule.reward ω.2.2 Finset.univ ω.1 ω.2.1 -
      π.rule.reward ω.2.2 Finset.univ (fun i => display b h i (ω.1 i)) ω.2.1 = _
    unfold Policy.reward Policy.mappedReward
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hsel := π.rule.pullbackValuesBy_actualSelects_iff id (fun _ => display b h)
      ω.2.2 Finset.univ ω.1 ω.2.1 i
    change σ.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i ↔
      π.rule.ActualSelects ω.2.2 Finset.univ (fun i => display b h i (ω.1 i)) ω.2.1 i at hsel
    rw [← hsel]
    split_ifs <;> simp [display]
  have he := congrArg (fun F : π.World → ℝ => ∫ ω, F ω ∂μ) hp
  rw [integral_sub' hr hi,
    hmap.hasLaw.integral_comp π.measurable_realizedReward.aestronglyMeasurable] at he
  have hh' := accepted_tail_sum P σ b ha h
  have fin : σ.expectedReward P - π.expectedReward Q =
      h * ∑ i, σ.rule.reachProbability P σ.seedLaw i * rowMass P b i := he.trans hh'
  dsimp only
  exact sub_eq_iff_eq_add'.mp fin

theorem shift_cost (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {h z : ℝ} (hh : 0 < h) (hb : ∀ i, h ≤ b i) (hz : 0 < z)
    (π : RandomizedPolicy n)
    (hoptimal : π.scalarObjective (shiftedRows P b h hb) 1 z =
      optimalScalarValue (shiftedRows P b h hb) 1 z)
    (ha : acceptsAbove (π.pullbackValuesIndexed (display b h) (display_measurable b h)) P b) :
    let σ := π.pullbackValuesIndexed (display b h) (display_measurable b h)
    (∑ i, σ.rule.reachProbability P σ.seedLaw i * rowMass P b i) ≤
      optimalCompetitiveRatio * (eligibilityInstance P b).expectedMaximum + scalarGap P 1 z / h := by
  let Q := shiftedRows P b h hb
  let σ := π.pullbackValuesIndexed (display b h) (display_measurable b h)
  have hQ := shift_integrable P hP hh.le hb
  have h1 := shift_reward P hP hh.le hb π ha
  have h2 := π.expectedDuration_mapValues P (display b h) (display_measurable b h)
    (display_nonneg P hb)
  have h3 := shifted_prophet P hP hh.le hb
  have h4 := scalarObjective_le_optimal σ P hP zero_le_one hz.le
  have h5 := globalScalar_inequality_of_integrable Q hQ zero_le_one hz.le
  change σ.expectedReward P = π.expectedReward Q + _ at h1
  change π.expectedDuration Q = σ.expectedDuration P at h2
  rw [σ.scalarObjective_eq P hP] at h4
  rw [π.scalarObjective_eq Q hQ] at hoptimal
  dsimp only
  unfold scalarGap
  apply le_of_mul_le_mul_right _ hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne']
  rw [h2] at hoptimal
  linarith only [h1,hoptimal,h4,h5,
    mul_le_mul_of_nonneg_left h3 optimalCompetitiveRatio_nonnegative]

end

end ProphetSecretary.FixedHorizon
