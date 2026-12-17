import ProphetSecretary.Model.DurationThreshold
import ProphetSecretary.Probability.ClockRotation
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Clock rotation and duration sensitivity

Rotating all independent uniform clocks moves a selected arrival forward.
Arrivals that wrap to the beginning only remove identities from the unseen
set, so the shifted threshold comparison remains valid.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

lemma unseen_rotatedClock_subset (x u : Fin n → ℝ) {η t : ℝ} (ht : t<1-η) :
    unseen (history Finset.univ x (fun j => rotateUniformClock η (u j)) (t+η))⊆
      unseen (history Finset.univ x u t) := by
  intro j hj
  simp only [unseen,Finset.mem_filter,Finset.mem_univ,true_and,history] at hj ⊢
  by_cases h : u j<t
  · have he : rotateUniformClock η (u j)=u j+η := if_pos (h.trans ht)
    rw [if_pos (by rw [he]; linarith only [h])] at hj
    contradiction
  · simp only [if_neg h]

/-- A pointwise coupling bound for different design duration coefficients. -/
theorem Instance.cappedValueRule_duration_rotation (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ)
    {w c d : ℝ} (hw : 0<w) (hc : 0<c) (hcd : c≤d)
    (x u : Fin n → ℝ) (hu : ∀ i,0≤u i) :
    (Q.cappedValueRule cap w d).stoppingTime () Finset.univ x
        (fun j => rotateUniformClock (1-c/d) (u j))≤
      (Q.cappedValueRule cap w c).stoppingTime () Finset.univ x u+(1-c/d) := by
  let π := Q.cappedValueRule cap w c
  let ρ := Q.cappedValueRule cap w d
  let η := 1-c/d
  let t := π.stoppingTime () Finset.univ x u
  have ht0 : 0≤t := π.stoppingTime_nonneg _ _ _ _ hu
  by_cases ht : t+η<1
  · have ht' : t<1-η := by linarith only [ht]
    have ht1 : t<1 := by
      have hd : 0<d := hc.trans_le hcd
      have hη : 0≤η := sub_nonneg.mpr ((div_le_one hd).mpr hcd)
      linarith only [ht,hη]
    have hm : t∈π.stopTimes () Finset.univ x u := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with he | hm
    · exact (ne_of_lt ht1 he).elim
    · obtain ⟨i,hi,hit⟩ := Finset.mem_image.mp hm
      have hui : u i=t := hit
      have hnew : rotateUniformClock η (u i)=t+η := by
        rw [hui,rotateUniformClock,if_pos ht']
      have ha : i∈ρ.accepted () Finset.univ x (fun j => rotateUniformClock η (u j)) := by
        apply (ρ.mem_accepted () Finset.univ x (fun j => rotateUniformClock η (u j)) i).mpr
        refine ⟨Finset.mem_univ i,?_⟩
        have hold := ((π.mem_accepted () Finset.univ x u i).mp hi).2
        change Decidable.decide (Q.cappedValueThreshold cap w c _ (u i) i≤x i)=true at hold
        change Decidable.decide (Q.cappedValueThreshold cap w d _
          (rotateUniformClock η (u i)) i≤x i)=true
        apply decide_eq_true
        rw [hnew]
        have hcomp := Q.cappedValueThreshold_shift_comparison hQ cap hw hc hcd ht0 ht.le
          (unseen_rotatedClock_subset x u ht') i
        simpa only [hnew] using hcomp.trans (hui ▸ of_decide_eq_true hold)
      have hb := ρ.stoppingTime_le_of_accepted () Finset.univ x
        (fun j => rotateUniformClock η (u j)) i ha
      exact hb.trans_eq hnew
  · exact (ρ.stoppingTime_le_one _ _ _ _).trans (le_of_not_gt ht)

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Instance.cappedValuePolicy (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ)
    {w c : ℝ} (hw : 0≤w) (hc : 0≤c) : RandomizedPolicy n where
  Seed := Unit
  seedLaw := Measure.dirac ()
  rule := Q.cappedValueRule cap w c
  measurable_rule := Q.cappedValueRule_isMeasurable hQ cap hw hc

noncomputable def RandomizedPolicy.rotateClocks (π : RandomizedPolicy n) (η : ℝ)
    (ω : π.World) : π.World :=
  (ω.1,(fun i => ProphetSecretary.Probability.rotateUniformClock η (ω.2.1 i)),ω.2.2)

lemma RandomizedPolicy.rotateClocks_measurePreserving (π : RandomizedPolicy n)
    (P : Instance n) {η : ℝ} (hη0 : 0≤η) (hη1 : η≤1) :
    MeasurePreserving (π.rotateClocks η) (P.worldLaw π.seedLaw) (P.worldLaw π.seedLaw) :=
  (MeasurePreserving.id _).prod
    ((measurePreserving_pi _ _ (fun _ : Fin n =>
      ProphetSecretary.Probability.rotateUniformClock_measurePreserving hη0 hη1)).prod
      (MeasurePreserving.id _))

/-- The duration increment bound holds under any independent evaluation law,
including laws different from the design instance. -/
theorem Instance.cappedValuePolicy_duration_increment (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ) (P : Instance n)
    {w c d : ℝ} (hw : 0<w) (hc : 0<c) (hcd : c≤d) :
    let hd : 0<d := hc.trans_le hcd
    0≤(Q.cappedValuePolicy hQ cap hw.le hd.le).expectedDuration P-
      (Q.cappedValuePolicy hQ cap hw.le hc.le).expectedDuration P ∧
    (Q.cappedValuePolicy hQ cap hw.le hd.le).expectedDuration P-
      (Q.cappedValuePolicy hQ cap hw.le hc.le).expectedDuration P≤1-c/d := by
  let hd : 0<d := hc.trans_le hcd
  let π := Q.cappedValuePolicy hQ cap hw.le hc.le
  let ρ := Q.cappedValuePolicy hQ cap hw.le hd.le
  let η := 1-c/d
  have hη0 : 0≤η := sub_nonneg.mpr ((div_le_one hd).mpr hcd)
  have hη1 : η≤1 := by dsimp only [η]; linarith only [div_nonneg hc.le hd.le]
  have hMP := ρ.rotateClocks_measurePreserving P hη0 hη1
  have hI : Integrable (fun ω => ρ.realizedDuration (ρ.rotateClocks η ω))
      (P.worldLaw ρ.seedLaw) := hMP.integrable_comp_of_integrable (ρ.integrable_realizedDuration P)
  have h₁ := integral_mono_ae (π.integrable_realizedDuration P) (ρ.integrable_realizedDuration P)
    (Filter.Eventually.of_forall (fun ω : π.World =>
      Q.cappedValueRule_stoppingTime_mono_duration hQ cap hw hc.le hcd ω.1 ω.2.1 Finset.univ))
  have h₂ := integral_mono_ae hI ((π.integrable_realizedDuration P).add (integrable_const η))
    (show ∀ᵐ ω : π.World ∂P.worldLaw π.seedLaw,
      ρ.realizedDuration (ρ.rotateClocks η ω)≤π.realizedDuration ω+η by
      filter_upwards [P.world_clocks_mem_unitInterval π.seedLaw] with ω hu
      exact Q.cappedValueRule_duration_rotation hQ cap hw hc hcd ω.1 ω.2.1 (fun i => (hu i).1))
  change (∫ ω : ρ.World,ρ.realizedDuration (ρ.rotateClocks η ω) ∂P.worldLaw ρ.seedLaw)≤
    ∫ ω : π.World,π.realizedDuration ω+η ∂P.worldLaw π.seedLaw at h₂
  have hEq : (∫ ω : ρ.World,ρ.realizedDuration (ρ.rotateClocks η ω) ∂P.worldLaw ρ.seedLaw)=
      ρ.expectedDuration P :=
    hMP.hasLaw.integral_comp ρ.measurable_realizedDuration.aestronglyMeasurable
  rw [hEq,integral_add (π.integrable_realizedDuration P) (integrable_const η),
    integral_const,probReal_univ,smul_eq_mul,one_mul] at h₂
  change ρ.expectedDuration P≤π.expectedDuration P+η at h₂
  exact ⟨sub_nonneg.mpr h₁,by linarith only [h₂]⟩

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

/-- `lem:duration-lipschitz`: fixed design and cap, arbitrary evaluation law. -/
theorem Instance.cappedValuePolicy_duration_log_increment (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (cap : Option ℝ) (P : Instance n)
    {w c d : ℝ} (hw : 0<w) (hc : 0<c) (hcd : c≤d) :
    let hd : 0<d := hc.trans_le hcd
    0≤(Q.cappedValuePolicy hQ cap hw.le hd.le).expectedDuration P-
      (Q.cappedValuePolicy hQ cap hw.le hc.le).expectedDuration P ∧
    (Q.cappedValuePolicy hQ cap hw.le hd.le).expectedDuration P-
      (Q.cappedValuePolicy hQ cap hw.le hc.le).expectedDuration P≤Real.log (d/c) := by
  have hd : 0<d := hc.trans_le hcd
  obtain ⟨h0,h1⟩ := Q.cappedValuePolicy_duration_increment hQ cap P hw hc hcd
  refine ⟨h0,h1.trans ?_⟩
  simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hd hc)

end ProphetSecretary.Model
