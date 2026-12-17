import ProphetSecretary.FixedHorizon.CompressionLocal
import ProphetSecretary.Model.BellmanResidual
import ProphetSecretary.Model.LawThresholdVariation
import ProphetSecretary.Model.PrefixSurvival
import ProphetSecretary.Model.TopRankSet
import ProphetSecretary.Model.SingleIdentityAfter
import ProphetSecretary.Probability.UniformHazard

/-!
# Clock-conditional survival for the outside design

When inactive identities are replaced by extra variables, the outside
threshold rule still uses the original zero-marginal continuation values.
For fixed clocks its survival is a product of the corresponding rejection
probabilities. The loss of survival is bounded by the probability of an
early extra acceptance.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

noncomputable def designThreshold (Q : Instance n) (z : ℝ) (u : Fin n → ℝ) (k : Fin n) : ℝ :=
  Q.continuationAtArrival 1 z (fun _ => 0) u k

noncomputable def survive (Q P : Instance n) (z : ℝ) (u : Fin n → ℝ) (i k : Fin n) : ℝ :=
  if u k < u i then (P.law k).real (Iio (designThreshold Q z u k)) else 1

lemma survive_nonneg (Q P : Instance n) (z : ℝ) (u : Fin n → ℝ) (i k : Fin n) :
    0 ≤ survive Q P z u i k := by
  unfold survive
  split
  · exact measureReal_nonneg
  · exact zero_le_one

lemma survive_le_one (Q P : Instance n) (z : ℝ) (u : Fin n → ℝ) (i k : Fin n) :
    survive Q P z u i k ≤ 1 := by
  unfold survive
  split
  · exact measureReal_le_one
  · exact le_rfl

lemma designThreshold_floor (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 ≤ z) (u : Fin n → ℝ) (k : Fin n) :
    z * (1 - u k) ≤ designThreshold Q z u k :=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) hz).trans
    (Q.durationWeight_le_continuationValue hQ _ (le_max_left _ _) zero_le_one hz)

lemma zero_survive (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 < z) (u : Fin n → ℝ) (i k : Fin n) (hu : u i ≤ 1)
    (hk : Q.law k = Measure.dirac 0) :
    survive Q Q z u i k = 1 := by
  unfold survive
  split
  · next hki =>
      have hp := (mul_pos hz (sub_pos.mpr (hki.trans_le hu))).trans_le
        (designThreshold_floor Q hQ hz.le u k)
      simp [hk, Measure.real, hp]
  · rfl

lemma clock_reach_product (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 ≤ z) (u : Fin n → ℝ) (i : Fin n) (hu : u i ≤ 1) :
    ((Q.valuePolicy hQ zero_le_one hz).rule : Policy Unit n).clockConditionalReach P (Measure.dirac ()) u i =
      ∏ k, survive Q P z u i k := by
  let π : Policy Unit n := (Q.valuePolicy hQ zero_le_one hz).rule
  let sets := fun k => if u k < u i then Iio (designThreshold Q z u k) else Set.univ
  have hdecision (x : Fin n → ℝ) (k : Fin n) :
      π.action () Finset.univ x u k = true ↔ designThreshold Q z u k ≤ x k := by
    have h := Q.valuePolicy_action_iff_continuation hQ zero_lt_one hz x u k
    rw [one_mul, Q.continuationAtArrival_values_invariant 1 z x (fun _ => 0)] at h
    exact h
  have hset : {p : (Fin n → ℝ) × Unit | π.Reaches p.2 p.1 u i} =
      (Set.univ.pi sets) ×ˢ Set.univ := by
    ext p
    rcases p with ⟨x,⟨⟩⟩
    change π.Reaches () x u i ↔ (x, ()) ∈ _
    simp only [Policy.Reaches, π.le_stoppingTime_iff_no_earlier_acceptance _ _ _ _ hu,
      Set.mem_prod, Set.mem_univ, and_true, Set.mem_pi, forall_true_left]
    apply forall_congr'
    intro k
    by_cases hk : u k < u i
    · have hfalse : π.action () Finset.univ x u k = false ↔ x k < designThreshold Q z u k := by
        rw [← not_le, ← hdecision]
        exact iff_of_eq (Bool.not_eq_true _).symm
      simp only [sets, if_pos hk, hk, true_implies, Set.mem_Iio, hfalse, Finset.mem_univ]
    · simp [hk, sets]
  change (P.valuesLaw.prod (Measure.dirac ())).real
    {p : (Fin n → ℝ) × Unit | π.Reaches p.2 p.1 u i} = _
  rw [hset, measureReal_prod_prod, probReal_univ, mul_one, Measure.real, Instance.valuesLaw,
    Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : u k < u i <;> simp [sets, survive, hk, Measure.real]

/-- An independent extra clock can interrupt survival only after this cutoff. -/
noncomputable def eligibleTail (P : Instance n) (z : ℝ) (k : Fin n) (u : Fin n → ℝ) : ℝ :=
  (P.law k).real (Ici (z * (1-u k)))

lemma clock_reach_difference (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (D : Finset (Fin n)) (hzero : ∀ j ∈ D, Q.law j = Measure.dirac 0)
    (hout : ∀ j ∉ D, P.law j = Q.law j)
    {z : ℝ} (hz : 0 < z) (u : Fin n → ℝ) (i : Fin n) (hu : u i ≤ 1) :
    let π : Policy Unit n := (Q.valuePolicy hQ zero_le_one hz.le).rule
    π.clockConditionalReach P (Measure.dirac ()) u i ≤ π.clockConditionalReach Q (Measure.dirac ()) u i ∧
    π.clockConditionalReach Q (Measure.dirac ()) u i - π.clockConditionalReach P (Measure.dirac ()) u i ≤
        ∑ j ∈ D, eligibleTail P z j u := by
  dsimp only
  have h1 : Policy.clockConditionalReach (Seed := Unit)
      (Q.valuePolicy hQ zero_le_one hz.le).rule P (Measure.dirac ()) u i = ∏ k, survive Q P z u i k :=
    clock_reach_product Q P hQ hz.le u i hu
  have h2 : Policy.clockConditionalReach (Seed := Unit)
      (Q.valuePolicy hQ zero_le_one hz.le).rule Q (Measure.dirac ()) u i = ∏ k, survive Q Q z u i k :=
    clock_reach_product Q Q hQ hz.le u i hu
  rw [h1, h2]
  have hle (k) : survive Q P z u i k ≤ survive Q Q z u i k := by
    by_cases hk : k ∈ D
    · rw [zero_survive Q hQ hz u i k hu (hzero _ hk)]
      exact survive_le_one _ _ _ _ _ _
    · simp only [survive, hout k hk, le_rfl]
  refine ⟨Finset.prod_le_prod (fun k _ => survive_nonneg _ _ _ _ _ _) (fun k _ => hle k), ?_⟩
  have htail (k : Fin n) : survive Q Q z u i k - survive Q P z u i k ≤
      if k ∈ D then eligibleTail P z k u else 0 := by
    by_cases hk : k ∈ D
    · rw [if_pos hk, zero_survive Q hQ hz u i k hu (hzero _ hk)]
      by_cases hki : u k < u i
      · rw [survive, if_pos hki]
        have he := measureReal_compl (μ := P.law k) (measurableSet_Iio (a := designThreshold Q z u k))
        rw [Set.compl_Iio, probReal_univ] at he
        rw [← he]
        exact measureReal_mono (Ici_subset_Ici.mpr (designThreshold_floor Q hQ hz.le u k))
      · rw [survive, if_neg hki, sub_self]
        exact measureReal_nonneg
    · simp only [if_neg hk, survive, hout k hk, sub_self, le_refl]
  have h := ProphetSecretary.Analysis.product_difference_le_sum Finset.univ
    (survive Q Q z u i) (survive Q P z u i)
    (fun k => if k ∈ D then eligibleTail P z k u else 0)
    (survive_nonneg _ _ _ _ _) hle (survive_le_one _ _ _ _ _) htail
  simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using h

end ProphetSecretary.FixedHorizon
