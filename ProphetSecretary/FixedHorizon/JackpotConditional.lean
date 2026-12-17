import ProphetSecretary.FixedHorizon.JackpotTelescope

/-!
# Conditioning a discrepancy increment on the observed extra clocks

For each clock separately, the compensated increment vanishes when that
clock is already observed. Otherwise the decision at the current time
cannot depend on its precise future value. Refreshing one coordinate proves
the conditional identity under the actual product law.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

noncomputable def centeredRing (t x : ℝ) : ℝ := (if x ≤ t then 1 else 0) - t

noncomputable def compensatedRing (t s x : ℝ) : ℝ :=
  centeredRing t x - centeredRing s x - ((s - t)/(1 - t)) * centeredRing t x

lemma centeredRing_mean {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, centeredRing t x ∂Instance.uniformClock) = 0 := by
  have hset : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  have h : (∫ x, if x ≤ t then (1:ℝ) else 0 ∂Instance.uniformClock) = t := by
    apply (integral_indicator_one (μ := Instance.uniformClock) (measurableSet_Iic (a := t))).trans
    rw [Instance.uniformClock,measureReal_restrict_apply measurableSet_Iic,hset,
      Real.volume_real_Icc_of_le ht.1,sub_zero]
  have hi : Integrable (fun x => if x ≤ t then (1:ℝ) else 0) Instance.uniformClock :=
    (integrable_const _).indicator measurableSet_Iic
  unfold centeredRing
  rw [integral_sub hi (integrable_const _),h,integral_const,probReal_univ,one_smul,sub_self]

lemma centeredRing_integrable (t : ℝ) : Integrable (centeredRing t) Instance.uniformClock :=
  ((integrable_const (1:ℝ)).indicator (measurableSet_Iic (a := t))).sub (integrable_const t)

lemma compensatedRing_measurable (t s : ℝ) : Measurable (compensatedRing t s) := by
  have hm (a : ℝ) : Measurable (centeredRing a) :=
    (Measurable.ite (measurableSet_Iic (a := a)) measurable_const measurable_const).sub_const a
  exact ((hm t).sub (hm s)).sub ((hm t).const_mul _)

lemma compensatedRing_mean {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ x, compensatedRing t s x ∂Instance.uniformClock) = 0 := by
  have hti := centeredRing_integrable t
  have hsi := centeredRing_integrable s
  unfold compensatedRing
  rw [integral_sub (f := fun x => centeredRing t x - centeredRing s x) (hti.sub hsi) (hti.const_mul _),integral_sub hti hsi,integral_const_mul,
    centeredRing_mean ht,centeredRing_mean hs]
  ring

lemma compensatedRing_past {t s x : ℝ} (ht : t < 1) (hts : t ≤ s) (hx : x ≤ t) :
    compensatedRing t s x = 0 := by
  simp only [compensatedRing,centeredRing,if_pos hx,if_pos (hx.trans hts)]
  field_simp [(sub_pos.mpr ht).ne']
  ring

theorem compensatedRing_test (i : Fin N) {t s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hts : t ≤ s) (hs : s ≤ 1)
    (g : (Fin N → ℝ) → ℝ) (hgm : Measurable g)
    (hgi : Integrable (fun ω => g ω * compensatedRing t s (ω i)) (Instance.clocksLaw N))
    (hpast : ∀ ω : Fin N → ℝ, ∀ x : ℝ, t < x →
      g (Function.update ω i x) = g (Function.update ω i 1)) :
    (∫ ω, g ω * compensatedRing t s (ω i) ∂Instance.clocksLaw N) = 0 := by
  let H := fun ω : Fin N → ℝ => g ω * compensatedRing t s (ω i)
  have hm : Measurable H := hgm.mul ((compensatedRing_measurable t s).comp (measurable_pi_apply i))
  have hmap : MeasurePreserving (fun q : (Fin N → ℝ) × ℝ => Function.update q.1 i q.2)
      ((Instance.clocksLaw N).prod Instance.uniformClock) (Instance.clocksLaw N) :=
    measurePreserving_replaceCoordinate (fun _ : Fin N => Instance.uniformClock) i
  have he := integral_map (μ := (Instance.clocksLaw N).prod Instance.uniformClock)
    hmap.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmap.map_eq] at he
  change (∫ ω, H ω ∂Instance.clocksLaw N) = 0
  have hgi' : Integrable (fun q : (Fin N → ℝ) × ℝ => H (Function.update q.1 i q.2))
      ((Instance.clocksLaw N).prod Instance.uniformClock) := hmap.integrable_comp_of_integrable hgi
  rw [he,integral_prod _ hgi']
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun ω => ?_
  have hinner : (fun x : ℝ => H (Function.update ω i x)) =
      (fun x : ℝ => g (Function.update ω i 1) * compensatedRing t s x) := by
    funext x
    simp only [H,Function.update_self]
    by_cases hx : t < x
    · rw [hpast ω x hx]
    · rw [compensatedRing_past ht1 hts (le_of_not_gt hx),mul_zero,mul_zero]
  change (∫ x, H (Function.update ω i x) ∂Instance.uniformClock) = 0
  rw [hinner,integral_const_mul,compensatedRing_mean ⟨ht0,ht1.le⟩ ⟨ht0.trans hts,hs⟩,mul_zero]

end ProphetSecretary.FixedHorizon
