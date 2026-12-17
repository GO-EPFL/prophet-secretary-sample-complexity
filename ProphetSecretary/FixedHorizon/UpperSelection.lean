import ProphetSecretary.FixedHorizon.UpperOverlap
import ProphetSecretary.Model.MappedBellmanLoss
import Mathlib.Probability.HasLaw

/-!
# Selection on an entire upper segment

If every value above a row-specific threshold is accepted upon reach,
the probability of selecting from the segment is a sum of marginal tail
probabilities times actual reach probabilities. The quadratic reach bound
then gives a cubic correction in those marginal probabilities.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def acceptsAbove (π : RandomizedPolicy n) (P : Instance n) (b : Fin n → ℝ) : Prop :=
  ∀ i, ∀ᵐ ω : π.World ∂P.worldLaw π.seedLaw,
    b i < ω.1 i → π.rule.Reaches ω.2.2 ω.1 ω.2.1 i →
      π.rule.action ω.2.2 Finset.univ ω.1 ω.2.1 i = true

def dominatesPending (π : RandomizedPolicy n) : Prop :=
  ∀ i r x u, (∀ j, 0 ≤ x j) → (∀ j, u j ∈ Icc (0:ℝ) 1) →
    π.rule.stoppingTime r Finset.univ x u ≤ π.rule.pendingTime r x u i

lemma accepted_tail_eq (P : Instance n) (π : RandomizedPolicy n) (b : Fin n → ℝ)
    (hacc : acceptsAbove π P b) (i : Fin n) :
    ∀ᵐ ω : π.World ∂P.worldLaw π.seedLaw,
      (π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i ∧ b i < ω.1 i) ↔
      (π.rule.Reaches ω.2.2 ω.1 ω.2.1 i ∧ b i < ω.1 i) := by
  filter_upwards [hacc i, P.world_clocks_distinct π.seedLaw] with ω ha hu
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨π.rule.selects_implies_reaches _ _ _ h.1,hb⟩
  · rintro ⟨hr,hb⟩
    have hmem := (π.rule.mem_accepted ω.2.2 Finset.univ ω.1 ω.2.1 i).mpr
      ⟨Finset.mem_univ _, ha hb hr⟩
    have hstop := π.rule.stoppingTime_le_of_accepted _ _ _ _ _ hmem
    exact ⟨(π.rule.actualSelects_iff_selects _ _ _ _ hu i).mpr
      ⟨hmem, le_antisymm hr hstop⟩, hb⟩

lemma accepted_tail_probability (P : Instance n) (π : RandomizedPolicy n) (b : Fin n → ℝ)
    (hacc : acceptsAbove π P b) (i : Fin n) :
    (P.worldLaw π.seedLaw).real {ω : π.World |
      π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i ∧ b i < ω.1 i} =
      π.rule.reachProbability P π.seedLaw i * rowMass P b i := by
  have h := π.rule.reachedTailProbability_eq π.measurable_rule P π.seedLaw i (b i)
  refine (measureReal_congr ?_).trans h
  filter_upwards [accepted_tail_eq P π b hacc i] with ω hω
  exact propext hω

lemma accepted_tail_sum (P : Instance n) (π : RandomizedPolicy n) (b : Fin n → ℝ)
    (hacc : acceptsAbove π P b) (h : ℝ) :
    (∫ ω : π.World, π.rule.mappedReward (fun i x => h * eligible b i x)
      ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw π.seedLaw) =
      h * ∑ i, π.rule.reachProbability P π.seedLaw i * rowMass P b i := by
  let μ := P.worldLaw π.seedLaw
  let E (i : Fin n) := {ω : π.World |
    π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i ∧ b i < ω.1 i}
  have hm (i : Fin n) : MeasurableSet (E i) :=
    (π.rule.measurableSet_actualSelects π.measurable_rule (measurable_snd.comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp measurable_fst)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
      Finset.univ i).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst))
  have heq (ω : π.World) : π.rule.mappedReward (fun i x => h * eligible b i x)
      ω.2.2 Finset.univ ω.1 ω.2.1 = ∑ i, (E i).indicator (fun _ => h) ω := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [E, mem_setOf_eq, Set.indicator, eligible]
    split_ifs <;> simp_all
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hm i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const h (hm i), smul_eq_mul, mul_comm h]
  exact congrArg (fun x : ℝ => x*h) (accepted_tail_probability P π b hacc i)

theorem cubic_reach_gain (P : Instance n) (π : RandomizedPolicy n) (b : Fin n → ℝ)
    (hacc : acceptsAbove π P b) (hdom : dominatesPending π)
    (hT : 1/4 ≤ π.expectedDuration P) :
    π.expectedDuration P * totalMass P b + (∑ i, (rowMass P b i)^3)/32 ≤
      ∑ i, π.rule.reachProbability P π.seedLaw i * rowMass P b i := by
  rw [totalMass, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let q := π.rule.reachProbability P π.seedLaw i
  let p := rowMass P b i
  let a := π.rule.selectionProbability P π.seedLaw i
  have hp : 0 ≤ p := rowMass_nonneg P b i
  have hsel : q*p ≤ a := by
    unfold q p
    rw [← accepted_tail_probability P π b hacc i]
    exact measureReal_mono (fun _ h => h.1)
  have hstrict : a^2/2 ≤ q - π.expectedDuration P :=
    π.rule.strict_reach_of_pending_domination π.measurable_rule P π.seedLaw i (hdom i)
  have hq : 1/4 ≤ q := by linarith only [hT,hstrict,sq_nonneg a]
  have ha : p/4 ≤ a := by linarith only [hsel,mul_le_mul_of_nonneg_right hq hp]
  have hg : p^2/32 ≤ q - π.expectedDuration P := by
    linarith only [hstrict,pow_le_pow_left₀ (by positivity : 0 ≤ p/4) ha 2]
  change π.expectedDuration P * p + p^3/32 ≤ q*p
  linarith only [mul_le_mul_of_nonneg_right hg hp]

end

end ProphetSecretary.FixedHorizon
