import ProphetSecretary.Statistics.ResidualComparison

/-!
# Chronological prefix comparison

The same complete-clock prefix maximum bounds every reached residual.
A residual over a later portion of the arrival order is a difference of
two prefixes. Empty instances and tied clocks are included.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics
variable {n : ℕ}

noncomputable def prefixSum (u ξ : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => ∑ i, ξ i
  | some j => ∑ i, if u i≤u j then ξ i else 0

noncomputable def prefixEnvelope (u ξ : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨none,Finset.mem_univ _⟩ (fun j : Option (Fin n) => |prefixSum u ξ j|)

lemma le_prefixEnvelope (u ξ : Fin n → ℝ) (j : Option (Fin n)) :
    |prefixSum u ξ j|≤prefixEnvelope u ξ := Finset.le_sup' (fun q : Option (Fin n) => |prefixSum u ξ q|) (Finset.mem_univ j)

lemma prefixEnvelope_nonnegative (u ξ : Fin n → ℝ) : 0≤prefixEnvelope u ξ :=
  (abs_nonneg _).trans (le_prefixEnvelope u ξ none)

lemma abs_prefixSum_le_prefixEnvelope (u ξ : Fin n → ℝ) (t : ℝ) :
    |∑ i, if u i≤t then ξ i else 0|≤prefixEnvelope u ξ := by
  let F := Finset.univ.filter fun i => u i≤t
  by_cases h : F.Nonempty
  · obtain ⟨j,hj,hMax⟩ := Finset.exists_max_image F u h
    have hjt : u j≤t := (Finset.mem_filter.mp hj).2
    have he (i : Fin n) : u i≤t ↔ u i≤u j :=
      ⟨fun hi => hMax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),fun hi => hi.trans hjt⟩
    simpa only [he,prefixSum] using le_prefixEnvelope u ξ (some j)
  · have he (i : Fin n) : ¬u i≤t := fun hi => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    simp only [he,if_false,Finset.sum_const_zero,abs_zero]
    exact prefixEnvelope_nonnegative u ξ

lemma abs_intervalSum_le_twice_prefixEnvelope (u ξ : Fin n → ℝ) (s t : ℝ) (hst : s≤t) :
    |∑ i, if s<u i ∧ u i≤t then ξ i else 0|≤2*prefixEnvelope u ξ := by
  have he : (∑ i, if s<u i ∧ u i≤t then ξ i else 0)=
      (∑ i, if u i≤t then ξ i else 0)-(∑ i, if u i≤s then ξ i else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : u i≤s
    · simp [hs,hs.trans hst,not_lt_of_ge hs]
    · simp [hs,lt_of_not_ge hs]
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (abs_prefixSum_le_prefixEnvelope u ξ t)
    (abs_prefixSum_le_prefixEnvelope u ξ s)).trans_eq (by ring))

lemma prefixEnvelope_le_sum_abs (u ξ : Fin n → ℝ) : prefixEnvelope u ξ≤∑ i,|ξ i| := by
  apply Finset.sup'_le
  intro j _
  cases j with
  | none => exact Finset.abs_sum_le_sum_abs _ _
  | some j =>
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_rfl
    · simpa only [abs_zero] using abs_nonneg (ξ i)

lemma measurable_prefixEnvelope {Ω : Type*} [MeasurableSpace Ω] {u ξ : Ω → Fin n → ℝ}
    (hu : ∀ i, Measurable fun ω => u ω i) (hξ : ∀ i, Measurable fun ω => ξ ω i) :
    Measurable fun ω => prefixEnvelope (u ω) (ξ ω) := by
  have hm : Measurable ((Finset.univ : Finset (Option (Fin n))).sup' ⟨none,Finset.mem_univ _⟩
      (fun j => fun ω => |prefixSum (u ω) (ξ ω) j|)) := by
    apply Finset.measurable_sup'
    intro j _
    apply continuous_abs.measurable.comp
    cases j with
    | none => exact Finset.measurable_sum _ (fun i _ => hξ i)
    | some j => exact Finset.measurable_sum _ (fun i _ => Measurable.ite
        (measurableSet_le (hu i) (hu j)) (hξ i) measurable_const)
  convert hm using 1
  funext ω
  exact (Finset.sup'_apply ⟨none, Finset.mem_univ _⟩
    (fun j : Option (Fin n) => fun ω => |prefixSum (u ω) (ξ ω) j|) ω).symm

end ProphetSecretary.Statistics

namespace ProphetSecretary.Model

variable {n : ℕ}
noncomputable def Instance.residualPrefixEnvelope (Q P : Instance n) (w c : ℝ) (u : Fin n → ℝ) : ℝ :=
  ProphetSecretary.Statistics.prefixEnvelope u (Q.transitionResidual P w c u)

lemma Instance.measurable_residualPrefixEnvelope (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hP : Integrable Instance.maximum P.valuesLaw)
    {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c) :
    Measurable (Q.residualPrefixEnvelope P w c) :=
  ProphetSecretary.Statistics.measurable_prefixEnvelope (fun i => measurable_pi_apply i)
    (fun i => Q.measurable_transitionResidual P hQ hP hw hc (fun j => measurable_pi_apply j) i)

lemma Instance.integrable_residualPrefixEnvelope (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hP : Integrable Instance.maximum P.valuesLaw)
    {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c) :
    Integrable (Q.residualPrefixEnvelope P w c) (Instance.clocksLaw n) := by
  apply Integrable.of_bound (Q.measurable_residualPrefixEnvelope P hQ hP hw hc).aestronglyMeasurable
    (w * (Q.totalFirstMoment + P.totalFirstMoment))
  filter_upwards [] with u
  have h0 : 0 ≤ Q.residualPrefixEnvelope P w c u := ProphetSecretary.Statistics.prefixEnvelope_nonnegative _ _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  apply (ProphetSecretary.Statistics.prefixEnvelope_le_sum_abs _ _).trans
  calc
    (∑ i, |Q.transitionResidual P w c u i|) ≤
        ∑ i, w * ((∫ x, x ∂Q.law i) + ∫ x, x ∂P.law i) :=
      Finset.sum_le_sum (fun i _ => Q.abs_transitionResidual_le P hQ hP hw.le hc u i)
    _ = _ := by simp only [Instance.totalFirstMoment, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma Policy.abs_reachedTransitionResidual_le_prefix {Seed : Type*} (π : Policy Seed n)
    (Q P : Instance n) (w c : ℝ) (r : Seed) (x u : Fin n → ℝ) :
    |π.reachedTransitionResidual Q P w c r x u| ≤ Q.residualPrefixEnvelope P w c u := by
  exact ProphetSecretary.Statistics.abs_prefixSum_le_prefixEnvelope u (Q.transitionResidual P w c u)
    (π.stoppingTime r Finset.univ x u)

noncomputable def Instance.expectedResidualPrefixEnvelope (Q P : Instance n) (w c : ℝ) : ℝ :=
  ∫ u, Q.residualPrefixEnvelope P w c u ∂Instance.clocksLaw n

lemma Instance.expectedResidualPrefixEnvelope_nonnegative (Q P : Instance n) (w c : ℝ) :
    0 ≤ Q.expectedResidualPrefixEnvelope P w c :=
  integral_nonneg (fun _ => ProphetSecretary.Statistics.prefixEnvelope_nonnegative _ _)

/-- The signed residual of every admissible policy is controlled by the same
clock-only prefix envelope. This statement is pathwise in a future training outcome. -/
theorem RandomizedPolicy.abs_expectedReachedTransitionResidual_le_prefix (π : RandomizedPolicy n)
    (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c) :
    |π.expectedReachedTransitionResidual Q P w c| ≤ Q.expectedResidualPrefixEnvelope P w c := by
  have hp : MeasurePreserving (fun ω : π.World => ω.2.1) (P.worldLaw π.seedLaw) (Instance.clocksLaw n) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hE := Q.integrable_residualPrefixEnvelope P hQ hP hw hc
  have hEW := hp.integrable_comp_of_integrable hE
  have hR := π.rule.integrable_reachedTransitionResidual π.measurable_rule Q P hQ hP π.seedLaw hw hc
  have hmap := integral_map (μ := P.worldLaw π.seedLaw) hp.measurable.aemeasurable
    (Q.measurable_residualPrefixEnvelope P hQ hP hw hc).aestronglyMeasurable
  rw [hp.map_eq] at hmap
  change |∫ ω : π.World, π.rule.reachedTransitionResidual Q P w c ω.2.2 ω.1 ω.2.1 ∂P.worldLaw π.seedLaw| ≤ _
  calc
    _ ≤ ∫ ω : π.World, |π.rule.reachedTransitionResidual Q P w c ω.2.2 ω.1 ω.2.1| ∂P.worldLaw π.seedLaw :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω : π.World, Q.residualPrefixEnvelope P w c ω.2.1 ∂P.worldLaw π.seedLaw :=
      integral_mono hR.abs (hEW)
        (fun ω => π.rule.abs_reachedTransitionResidual_le_prefix Q P w c ω.2.2 ω.1 ω.2.1)
    _ = Q.expectedResidualPrefixEnvelope P w c := by
      rw [← hmap]
      rfl

/-- Actual cross-law value comparison from the two scalar optimizers and the
nonnegative action-loss term. No empirical unbiasedness is asserted here. -/
theorem Instance.abs_value_difference_le_residualPrefix (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hP : Integrable Instance.maximum P.valuesLaw)
    {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c) :
    |optimalScalarValue Q w c - optimalScalarValue P w c| ≤
      Q.expectedResidualPrefixEnvelope P w c := by
  let ρ := Q.valuePolicy hQ hw.le hc
  let π := P.valuePolicy hP hw.le hc
  have hρ := ρ.bellman_residualIdentity_split Q P hQ hP hw hc
  rw [Q.valuePolicy_expectedDesignActionLoss_zero P hQ hw hc, add_zero] at hρ
  have hρbound := abs_le.mp (ρ.abs_expectedReachedTransitionResidual_le_prefix Q P hQ hP hw hc)
  have hρopt := scalarObjective_le_optimal ρ P hP hw.le hc
  have hπ := π.bellman_residualIdentity_split Q P hQ hP hw hc
  have hπopt : π.scalarObjective P w c = optimalScalarValue P w c := P.valuePolicy_optimal hP hw hc
  rw [hπopt] at hπ
  have hπbound := abs_le.mp (π.abs_expectedReachedTransitionResidual_le_prefix Q P hQ hP hw hc)
  have hloss := π.expectedReachedDesignActionLoss_nonnegative Q P w c
  rw [abs_le]
  constructor <;> linarith


end ProphetSecretary.Model
