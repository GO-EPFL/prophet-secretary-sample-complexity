import ProphetSecretary.FixedHorizon.CompressionInstance
import ProphetSecretary.Model.ValueTransform
import ProphetSecretary.Model.CompetitiveBasic
import ProphetSecretary.Model.ProphetWinner

/-!
Deleting low ranks keeps the instance near the benchmark. The identities
of zero observations are still available to every competing policy.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

/-- Value censoring at a measurable set for each identity. -/
noncomputable def censoredValue (E : Fin n → Set ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  (E i).indicator id x

lemma measurable_censoredValue {E : Fin n → Set ℝ} (hE : ∀ i, MeasurableSet (E i))
    (i : Fin n) : Measurable (censoredValue E i) :=
  measurable_id.indicator (hE i)

lemma censoredValue_mem {E : Fin n → Set ℝ} (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ censoredValue E i x ∧ censoredValue E i x ≤ x := by
  by_cases he : x ∈ E i <;> simp [censoredValue, he, hx]

noncomputable def censored (P : Instance n) (E : Fin n → Set ℝ)
    (hE : ∀ i, MeasurableSet (E i)) : Instance n :=
  P.mapValues (censoredValue E) (measurable_censoredValue hE)
    (fun i => (P.nonnegative i).mono fun _ hx => (censoredValue_mem i hx).1)

lemma censored_bounded (P : Instance n) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (E : Fin n → Set ℝ) (hE : ∀ i, MeasurableSet (E i)) :
    ∀ i, ∀ᵐ x ∂(censored P E hE).law i, x ≤ 1 := by
  intro i
  apply (ae_map_iff (measurable_censoredValue hE i).aemeasurable measurableSet_Iic).mpr
  filter_upwards [P.nonnegative i, hcap i] with x hx hx1
  exact (censoredValue_mem (E := E) i hx).2.trans hx1

lemma positiveCount_censored_le (P : Instance n) (E : Fin n → Set ℝ)
    (hE : ∀ i, MeasurableSet (E i)) :
    (censored P E hE).positiveCount ≤ ∑ i, (P.law i).real (E i) := by
  unfold Instance.positiveCount Instance.tailCount
  apply Finset.sum_le_sum
  intro i _
  change ((P.law i).map (censoredValue E i)).real (Ioi 0) ≤ _
  rw [map_measureReal_apply (measurable_censoredValue hE i) measurableSet_Ioi]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_contra h
  change 0 < censoredValue E i x at hx
  simp [censoredValue, h] at hx

theorem censored_optimalScalarValue_le (P : Instance n)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (E : Fin n → Set ℝ)
    (hE : ∀ i, MeasurableSet (E i)) {w c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) :
    optimalScalarValue (censored P E hE) w c ≤ optimalScalarValue P w c := by
  have hP := P.integrable_maximum_of_bounded hcap
  let Q := censored P E hE
  have hQ := Q.integrable_maximum_of_bounded (censored_bounded P hcap E hE)
  let f := censoredValue E
  have hf := measurable_censoredValue hE
  have hnn : ∀ i, ∀ᵐ x ∂P.law i, 0 ≤ f i x :=
    fun i => (P.nonnegative i).mono fun _ hx => (censoredValue_mem i hx).1
  apply csSup_le (scalarValues_nonempty Q w c)
  rintro _ ⟨π, rfl⟩
  let πP := π.pullbackValuesIndexed f hf
  apply le_trans _ (scalarObjective_le_optimal πP P hP hw hc)
  rw [π.scalarObjective_eq Q hQ, πP.scalarObjective_eq P hP]
  have hT : π.expectedDuration Q = πP.expectedDuration P :=
    π.expectedDuration_mapValues P f hf hnn
  rw [hT]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hw
  have hp := P.transformWorld_measurePreserving f hf hnn π.seedLaw
  have heq := integral_map (μ := P.worldLaw π.seedLaw) hp.measurable.aemeasurable
    π.measurable_realizedReward.aestronglyMeasurable
  rw [hp.map_eq] at heq
  apply heq.trans_le
  apply integral_mono_ae (hp.integrable_comp_of_integrable (π.integrable_realizedReward Q hQ))
    (πP.integrable_realizedReward P hP)
  have hfst : MeasurePreserving (fun ω : Model.World n π.Seed => ω.1)
      (P.worldLaw π.seedLaw) P.valuesLaw := measurePreserving_fst
  filter_upwards [hfst.quasiMeasurePreserving.ae P.ae_nonnegative] with ω hω
  have hr := π.rule.pullbackValuesBy_reward_loss_le id (fun _ => f) ω.2.2
    Finset.univ ω.1 ω.2.1 (fun _ => 0) (fun _ => le_rfl)
    (fun i => sub_nonpos.mpr (censoredValue_mem (E := E) i (hω i)).2)
  rw [Finset.sum_const_zero] at hr
  exact sub_nonpos.mp hr

theorem censored_expectedMaximum_lower (P : Instance n)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (E : Fin n → Set ℝ)
    (hE : ∀ i, MeasurableSet (E i)) :
    P.expectedMaximum - P.valuesLaw.real {x | 0 < Instance.maximum x ∧
      ∃ i, ProphetWins x i ∧ x i ∉ E i} ≤ (censored P E hE).expectedMaximum := by
  let bad : Set (Fin n → ℝ) := {x | 0 < Instance.maximum x ∧
      ∃ i, ProphetWins x i ∧ x i ∉ E i}
  have hb : MeasurableSet bad := by
    have hm : MeasurableSet {x : Fin n → ℝ | 0 < Instance.maximum x} :=
      measurableSet_lt measurable_const Instance.measurable_maximum
    change MeasurableSet ({x : Fin n → ℝ | 0 < Instance.maximum x} ∩
      {x | ∃ i, ProphetWins x i ∧ x i ∉ E i})
    apply hm.inter
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun i => (measurableSet_prophetWins i).inter
      ((hE i).compl.preimage (measurable_pi_apply i))
  let Q := censored P E hE
  have hQ := Q.integrable_maximum_of_bounded (censored_bounded P hcap E hE)
  have hp := P.mapValues_measurePreserving (censoredValue E) (measurable_censoredValue hE)
    (fun i => (P.nonnegative i).mono fun _ hx => (censoredValue_mem i hx).1)
  have hϕ := hp.integrable_comp_of_integrable hQ
  have hcap' : ∀ᵐ x ∂P.valuesLaw, ∀ i, x i ≤ 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hcap i)
  have hbad := (integrable_const (1:ℝ) : Integrable (fun _ => (1:ℝ)) P.valuesLaw).indicator hb
  have hi := integral_mono_ae ((P.integrable_maximum_of_bounded hcap).sub hbad) hϕ (by
    filter_upwards [hcap'] with x hx
    change Instance.maximum x - bad.indicator (fun _ => (1 : ℝ)) x ≤
      Instance.maximum (fun i => censoredValue E i (x i))
    by_cases h : x ∈ bad
    · rw [Set.indicator_of_mem h]
      exact (sub_nonpos.mpr (Instance.maximum_le x zero_le_one hx)).trans
        (Instance.maximum_nonnegative _)
    · rw [Set.indicator_of_notMem h, sub_zero]
      by_cases hx0 : 0 < Instance.maximum x
      · obtain ⟨i, hi⟩ := exists_prophetWins hx0
        have he : x i ∈ E i := by
          by_contra hne
          exact h ⟨hx0, i, hi, hne⟩
        apply le_trans _ (Instance.le_maximum _ i)
        rw [censoredValue, Set.indicator_of_mem he, id_eq, hi.2.1]
      · exact (not_lt.mp hx0).trans (Instance.maximum_nonnegative _))
  simp only [Pi.sub_apply, Function.comp_apply] at hi
  rw [integral_sub (P.integrable_maximum_of_bounded hcap) hbad, integral_indicator_const (1 : ℝ) hb, smul_eq_mul, mul_one] at hi
  have hEq := integral_map (μ := P.valuesLaw) hp.measurable.aemeasurable Instance.measurable_maximum.aestronglyMeasurable
  rw [hp.map_eq] at hEq
  exact hi.trans_eq hEq.symm

theorem censored_gap_le (P : Instance n) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (E : Fin n → Set ℝ) (hE : ∀ i, MeasurableSet (E i))
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    normalizedScalarGap (censored P E hE) w ≤ normalizedScalarGap P w +
      P.valuesLaw.real {x | 0 < Instance.maximum x ∧ ∃ i, ProphetWins x i ∧ x i ∉ E i} := by
  have hV := censored_optimalScalarValue_le P hcap E hE hw.1 (sub_nonneg.mpr hw.2)
  have hM := censored_expectedMaximum_lower P hcap E hE
  have hC := optimalCompetitiveRatio_nonnegative
  have hCw := mul_le_one₀ optimalCompetitiveRatio_le_one hw.1 hw.2
  have hmiss : 0 ≤ P.valuesLaw.real {x | 0 < Instance.maximum x ∧
      ∃ i, ProphetWins x i ∧ x i ∉ E i} := measureReal_nonneg
  unfold normalizedScalarGap scalarGap
  linarith only [hV, mul_le_mul_of_nonneg_left hM (mul_nonneg hC hw.1),
    mul_le_mul_of_nonneg_right hCw hmiss]

end ProphetSecretary.FixedHorizon
