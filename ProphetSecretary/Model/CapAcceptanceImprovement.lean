import ProphetSecretary.Model.BellmanResidual
import ProphetSecretary.Model.CappedThresholdFamily
import ProphetSecretary.Reach.CappedThresholdComparison

/-!
# True-law improvement from accepting a reached cap

Accepting an additional offer whose true continuation is at most its
value removes future nonnegative Bellman losses. The comparison uses
complete admissible executions and the same independent policy seed.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

lemma Policy.reachedBellmanLoss_le_of_action_additions (π σ : Policy Seed n)
    (P : Instance n) (w c : ℝ) (r : Seed) (x u : Fin n → ℝ)
    (hAction : ∀ i,π.action r Finset.univ x u i=true → σ.action r Finset.univ x u i=true)
    (hLoss : ∀ i,σ.arrivalBellmanLoss P w c r x u i≤π.arrivalBellmanLoss P w c r x u i) :
    σ.reachedBellmanLoss P w c r x u≤π.reachedBellmanLoss P w c r x u := by
  have hτ := σ.stoppingTime_le_of_action_imp π r Finset.univ x u (fun i _ => hAction i)
  unfold Policy.reachedBellmanLoss
  apply Finset.sum_le_sum
  intro i _
  by_cases hσ : σ.Reaches r x u i
  · have hπ : π.Reaches r x u i := hσ.trans hτ
    simp only [hσ,hπ,if_true]
    exact hLoss i
  · simp only [hσ,if_false]
    split_ifs
    · exact π.arrivalBellmanLoss_nonnegative P w c r x u i
    · exact le_rfl

lemma RandomizedPolicy.regret_eq_expectedBellmanLoss (π : RandomizedPolicy n)
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0≤z) :
    optimalScalarValue P 1 z-π.scalarObjective P 1 z=π.expectedReachedDesignActionLoss P P 1 z := by
  have h := π.bellman_residualIdentity_split P P hP hP (by norm_num : (0:ℝ)<1) hz
  have he : π.expectedReachedTransitionResidual P P 1 z=0 := by
    unfold RandomizedPolicy.expectedReachedTransitionResidual Policy.reachedTransitionResidual
    simp only [Instance.transitionResidual,Instance.lawResidual,sub_self,ite_self,Finset.sum_const_zero,integral_zero]
  simpa only [he,zero_add] using h

noncomputable def Instance.canonicalCappedRandomizedPolicy (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (z : ℝ) (hz : 0≤z) : RandomizedPolicy n where
  Seed := Unit
  seedLaw := Measure.dirac ()
  rule := canonicalCappedPolicy Q z
  measurable_rule := canonicalCappedPolicy_isMeasurable Q hQ hz

lemma canonicalCappedPolicy_eq_valuePolicy_off_cap (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {z t x : ℝ} (hz : 0<z) (ht : t<1)
    (i : Fin n) (H : History n) (hx : x≠1) :
    (canonicalCappedPolicy Q z : Policy Unit n).decide () t i x H=
      (Q.valuePolicy hQ zero_le_one hz.le).rule.decide () t i x H := by
  have hθ := Q.valueThreshold_positive hQ (by norm_num : (0:ℝ)<1) hz ht (unseen H) i
  change decide (x=1 ∨ (0<x ∧ Q.valueThreshold 1 z (unseen H) t i≤x))=decide (Q.valueThreshold 1 z (unseen H) t i≤x)
  simp only [hx,false_or]
  by_cases h : Q.valueThreshold 1 z (unseen H) t i≤x
  · simp [h,hθ.trans_le h]
  · simp [h]

/-- Clipping a design policy at cap one improves its true scalar payoff
whenever the true initial additional value is at most one. -/
theorem Instance.canonicalCapped_scalarObjective_ge (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hP : Integrable Instance.maximum P.valuesLaw)
    {z : ℝ} (hz : 0<z) (hCap : P.expectedMaximum+z≤1) :
    (Q.valuePolicy hQ zero_le_one hz.le).scalarObjective P 1 z≤
      (Q.canonicalCappedRandomizedPolicy hQ z hz.le).scalarObjective P 1 z := by
  let π := Q.valuePolicy hQ zero_le_one hz.le
  let σ := Q.canonicalCappedRandomizedPolicy hQ z hz.le
  have hClocks : ∀ᵐ ω : World n Unit ∂P.worldLaw (Measure.dirac ()),∀ i,ω.2.1 i∈Ico (0:ℝ) 1 := by
    have hNe : ∀ᵐ ω : World n Unit ∂P.worldLaw (Measure.dirac ()),∀ i,ω.2.1 i≠1 :=
      ae_all_iff.mpr (fun i => (P.world_clock_measurePreserving (Measure.dirac ()) i).quasiMeasurePreserving.ae (Instance.uniformClock.ae_ne 1))
    filter_upwards [P.world_clocks_mem_unitInterval (Measure.dirac ()),hNe] with ω hu hn
    exact fun i => ⟨(hu i).1,lt_of_le_of_ne (hu i).2 (hn i)⟩
  have hPath : ∀ᵐ ω : World n Unit ∂P.worldLaw (Measure.dirac ()),
      σ.rule.reachedBellmanLoss P 1 z ω.2.2 ω.1 ω.2.1≤π.rule.reachedBellmanLoss P 1 z ω.2.2 ω.1 ω.2.1 := by
    filter_upwards [hClocks] with ω hu
    have hUnit : ω.2.2=() := Subsingleton.elim _ _
    rw [hUnit]
    apply Policy.reachedBellmanLoss_le_of_action_additions
    · intro i ha
      by_cases hx : ω.1 i=1
      · simp [σ,Instance.canonicalCappedRandomizedPolicy,Policy.action,canonicalCappedPolicy,cappedHistoryThresholdPolicy,hx]
      · rw [show σ.rule.action () Finset.univ ω.1 ω.2.1 i=π.rule.action () Finset.univ ω.1 ω.2.1 i from
          canonicalCappedPolicy_eq_valuePolicy_off_cap Q hQ hz (hu i).2 i _ hx]
        exact ha
    · intro i
      by_cases hx : ω.1 i=1
      · have hθ : P.continuationAtArrival 1 z ω.1 ω.2.1 i≤1 := by
          rw [P.continuationAtArrival_eq_threshold (by norm_num : (0:ℝ)<1)]
          have h := P.valueThreshold_le_initialValue hP (by norm_num : (0:ℝ)<1) hz.le (hu i).1 (unseen (history Finset.univ ω.1 ω.2.1 (ω.2.1 i))) i
          have hV := optimalScalarValue_le_benchmark P hP zero_le_one hz.le
          simp only [one_mul,div_one] at h ⊢
          exact h.trans (hV.trans (by simpa only [one_mul] using hCap))
        have hZero : σ.rule.arrivalBellmanLoss P 1 z () ω.1 ω.2.1 i=0 := by
          unfold Policy.arrivalBellmanLoss
          have ha : σ.rule.action () Finset.univ ω.1 ω.2.1 i=true := by simp [σ,Instance.canonicalCappedRandomizedPolicy,Policy.action,canonicalCappedPolicy,cappedHistoryThresholdPolicy,hx]
          simp [ha,hx,max_eq_left hθ]
        rw [hZero]
        exact π.rule.arrivalBellmanLoss_nonnegative P 1 z () ω.1 ω.2.1 i
      · unfold Policy.arrivalBellmanLoss
        rw [show σ.rule.action () Finset.univ ω.1 ω.2.1 i=π.rule.action () Finset.univ ω.1 ω.2.1 i from
          canonicalCappedPolicy_eq_valuePolicy_off_cap Q hQ hz (hu i).2 i _ hx]
        exact le_rfl
  have hIntegral := integral_mono_ae
    (σ.rule.integrable_reachedBellmanLoss_under σ.measurable_rule P P hP hP σ.seedLaw (by norm_num : (0:ℝ)<1) hz.le)
    (π.rule.integrable_reachedBellmanLoss_under π.measurable_rule P P hP hP π.seedLaw (by norm_num : (0:ℝ)<1) hz.le) hPath
  have hπ := π.regret_eq_expectedBellmanLoss P hP hz.le
  have hσ := σ.regret_eq_expectedBellmanLoss P hP hz.le
  change σ.expectedReachedDesignActionLoss P P 1 z≤π.expectedReachedDesignActionLoss P P 1 z at hIntegral
  linarith

end ProphetSecretary.Model
