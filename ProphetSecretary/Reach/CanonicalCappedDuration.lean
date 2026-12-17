import ProphetSecretary.Model.DurationClockCoupling
import ProphetSecretary.Reach.CappedThresholdComparison

/-!
# Duration sensitivity of the cap-accepting canonical family

The rule takes every reached cap and rejects zero. Rotating independent
uniform clocks preserves its evaluation law even when the design law differs.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ} {Seed : Type*}

lemma canonicalCappedPolicy_duration_rotation (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {c d : ℝ} (hc : 0<c) (hcd : c≤d)
    (r : Seed) (x u : Fin n → ℝ) (hu : ∀ i,0≤u i) :
    (canonicalCappedPolicy Q d).stoppingTime r Finset.univ x
      (fun j => rotateUniformClock (1-c/d) (u j))≤
      (canonicalCappedPolicy Q c).stoppingTime r Finset.univ x u+(1-c/d) := by
  let π : Policy Seed n := canonicalCappedPolicy Q c
  let ρ : Policy Seed n := canonicalCappedPolicy Q d
  let η := 1-c/d
  let t := π.stoppingTime r Finset.univ x u
  have ht0 : 0≤t := π.stoppingTime_nonneg _ _ _ _ hu
  by_cases ht : t+η<1
  · have ht' : t<1-η := by linarith only [ht]
    have ht1 : t<1 := by
      have hd : 0<d := hc.trans_le hcd
      have hη : 0≤η := sub_nonneg.mpr ((div_le_one hd).mpr hcd)
      linarith only [ht,hη]
    have hm : t∈π.stopTimes r Finset.univ x u := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with he | hm
    · exact (ne_of_lt ht1 he).elim
    · obtain ⟨i,hi,hit⟩ := Finset.mem_image.mp hm
      have hui : u i=t := hit
      have hnew : rotateUniformClock η (u i)=t+η := by rw [hui,rotateUniformClock,if_pos ht']
      have ha : i∈ρ.accepted r Finset.univ x (fun j => rotateUniformClock η (u j)) := by
        apply (ρ.mem_accepted r Finset.univ x _ i).mpr
        refine ⟨Finset.mem_univ i,?_⟩
        have hold := (π.mem_accepted r Finset.univ x u i).mp hi |>.2
        change Decidable.decide (x i=1 ∨ (0<x i ∧
          Q.valueThreshold 1 c (unseen (history Finset.univ x u (u i))) (u i) i≤x i))=true at hold
        change Decidable.decide (x i=1 ∨ (0<x i ∧
          Q.valueThreshold 1 d (unseen (history Finset.univ x (fun j => rotateUniformClock η (u j))
            (rotateUniformClock η (u i)))) (rotateUniformClock η (u i)) i≤x i))=true
        simp only [decide_eq_true_eq] at hold ⊢
        rcases hold with hCap | ⟨hx,hold⟩
        · exact Or.inl hCap
        · refine Or.inr ⟨hx,?_⟩
          have hcomp := Q.cappedValueThreshold_shift_comparison hQ none (by norm_num : (0:ℝ)<1) hc hcd ht0 ht.le
            (unseen_rotatedClock_subset x u ht') i
          change Q.valueThreshold 1 d _ (t+η) i≤Q.valueThreshold 1 c _ t i at hcomp
          rw [hnew]
          simpa only [hnew] using hcomp.trans (hui ▸ hold)
      exact (ρ.stoppingTime_le_of_accepted r Finset.univ x _ i ha).trans_eq hnew
  · exact (ρ.stoppingTime_le_one _ _ _ _).trans (le_of_not_gt ht)

lemma canonicalCappedPolicy_stoppingTime_mono_duration (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {c d : ℝ} (hc : 0≤c) (hcd : c≤d)
    (r : Seed) (x u : Fin n → ℝ) :
    (canonicalCappedPolicy Q c).stoppingTime r Finset.univ x u≤
      (canonicalCappedPolicy Q d).stoppingTime r Finset.univ x u := by
  apply Policy.stoppingTime_le_of_action_imp
  intro i _ hi
  simp only [Policy.action,canonicalCappedPolicy,cappedHistoryThresholdPolicy,canonicalCappedThreshold,
    decide_eq_true_eq] at hi ⊢
  rcases hi with hCap | ⟨hx,hi⟩
  · exact Or.inl hCap
  · refine Or.inr ⟨hx,?_⟩
    have h := Q.cappedValueThreshold_mono_duration hQ none (by norm_num : (0:ℝ)<1) hc hcd
      (unseen (history Finset.univ x u (u i))) (u i) i
    exact h.trans hi

variable [MeasurableSpace Seed]

/-- Cross-law logarithmic duration bound for the canonical cap-accepting rule. -/
theorem canonicalCappedPolicy_meanDuration_increment (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {c d : ℝ} (hc : 0<c) (hcd : c≤d) :
    0≤(canonicalCappedPolicy Q d : Policy Seed n).meanDuration P ν-
      (canonicalCappedPolicy Q c).meanDuration P ν ∧
    (canonicalCappedPolicy Q d : Policy Seed n).meanDuration P ν-
      (canonicalCappedPolicy Q c).meanDuration P ν≤1-c/d := by
  let π : Policy Seed n := canonicalCappedPolicy Q c
  let ρ : Policy Seed n := canonicalCappedPolicy Q d
  let η := 1-c/d
  have hd : 0<d := hc.trans_le hcd
  have hη0 : 0≤η := sub_nonneg.mpr ((div_le_one hd).mpr hcd)
  have hη1 : η≤1 := by dsimp only [η]; linarith only [div_nonneg hc.le hd.le]
  have hπ : π.IsMeasurable := canonicalCappedPolicy_isMeasurable Q hQ hc.le
  have hρ : ρ.IsMeasurable := canonicalCappedPolicy_isMeasurable Q hQ hd.le
  let R : World n Seed → World n Seed := fun ω => (ω.1,(fun j => rotateUniformClock η (ω.2.1 j)),ω.2.2)
  have hMP : MeasurePreserving R (P.worldLaw ν) (P.worldLaw ν) :=
    (MeasurePreserving.id _).prod
      ((measurePreserving_pi _ _ (fun _ : Fin n => rotateUniformClock_measurePreserving hη0 hη1)).prod (MeasurePreserving.id _))
  let fπ : World n Seed → ℝ := fun ω => π.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1
  let fρ : World n Seed → ℝ := fun ω => ρ.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1
  have hIπ : Integrable fπ (P.worldLaw ν) := P.integrable_worldTime ν π hπ Finset.univ
  have hIρ : Integrable fρ (P.worldLaw ν) := P.integrable_worldTime ν ρ hρ Finset.univ
  have hEq : (∫ ω,fρ (R ω) ∂P.worldLaw ν)=ρ.meanDuration P ν :=
    hMP.hasLaw.integral_comp (ρ.measurable_worldTime hρ Finset.univ).aestronglyMeasurable
  have hLo := integral_mono hIπ hIρ (fun ω => canonicalCappedPolicy_stoppingTime_mono_duration Q hQ hc.le hcd ω.2.2 ω.1 ω.2.1)
  have hHi := integral_mono_ae (hMP.integrable_comp_of_integrable hIρ) (hIπ.add (integrable_const η))
    (show ∀ᵐ ω ∂P.worldLaw ν,fρ (R ω)≤fπ ω+η by
      filter_upwards [P.world_clocks_mem_unitInterval ν] with ω hu
      exact canonicalCappedPolicy_duration_rotation Q hQ hc hcd ω.2.2 ω.1 ω.2.1 (fun j => (hu j).1))
  change (∫ ω,fρ (R ω) ∂P.worldLaw ν)≤∫ ω,fπ ω+η ∂P.worldLaw ν at hHi
  rw [hEq,integral_add hIπ (integrable_const η),integral_const,probReal_univ,one_smul] at hHi
  change ρ.meanDuration P ν≤π.meanDuration P ν+η at hHi
  exact ⟨sub_nonneg.mpr hLo,by linarith only [hHi]⟩

end ProphetSecretary.Model
