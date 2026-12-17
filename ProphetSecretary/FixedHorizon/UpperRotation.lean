import ProphetSecretary.FixedHorizon.UpperForced
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A rotation that preserves all observations up to the split

Moving the suffix clocks instead of all clocks keeps the count event fixed.
This allows the duration comparison to be integrated on the exceptional set
without a separate conditional-distribution construction.
-/

open MeasureTheory Set
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def rotateAfter (s η t : ℝ) : ℝ :=
  if t ≤ s then t else if t ≤ 1 - η then t + η else t + (s - (1 - η))

lemma rotateAfter_measurable (s η : ℝ) : Measurable (rotateAfter s η) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_id.add_const _) (measurable_id.add_const _))

lemma rotated_early {s η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    early s (rotateAfter s η t) = early s t := by
  unfold rotateAfter early
  split_ifs <;> first | rfl | linarith

lemma rotated_count {s η : ℝ} (hη : 0 ≤ η) (u : Fin n → ℝ) :
    centeredCount s (fun j => rotateAfter s η (u j)) = centeredCount s u := by
  simp only [centeredCount, rotated_early hη]

private lemma map_on_translation (f : ℝ → ℝ) (a b t : ℝ)
    (h : ∀ x ∈ Ioc a b, f x = x + t) :
    (volume.restrict (Ioc a b)).map f = volume.restrict (Ioc (a+t) (b+t)) := by
  have hmap := (measurePreserving_add_right (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Ioc (a := a+t) (b := b+t))
  have hs : (fun x => x+t) ⁻¹' Ioc (a+t) (b+t) = Ioc a b := by
    ext x
    simp
  rw [hs] at hmap
  refine (Measure.map_congr ?_).trans hmap.map_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact h x hx

private lemma splitInterval {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume : Measure ℝ).restrict (Ioc a c) =
      volume.restrict (Ioc a b) + volume.restrict (Ioc b c) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact Measure.restrict_union (Set.disjoint_left.mpr fun _ h1 h2 =>
    not_lt_of_ge h1.2 h2.1) measurableSet_Ioc

theorem rotateAfter_preserving {s η : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) (hu : s + η ≤ 1) :
    MeasurePreserving (rotateAfter s η) Instance.uniformClock Instance.uniformClock := by
  have hm := rotateAfter_measurable s η
  refine ⟨hm, ?_⟩
  have h1 := map_on_translation (rotateAfter s η) 0 s 0 (by
    intro t ht
    simp [rotateAfter, ht.2])
  have h2 := map_on_translation (rotateAfter s η) s (1-η) η (by
    intro t ht
    simp [rotateAfter, not_le.mpr ht.1, ht.2])
  have h3 := map_on_translation (rotateAfter s η) (1-η) 1 (s-(1-η)) (by
    intro t ht
    simp [rotateAfter, not_le.mpr ht.1, show ¬ t ≤ s by linarith [ht.1]])
  rw [zero_add, add_zero] at h1
  rw [sub_add_cancel] at h2
  rw [show 1-η + (s-(1-η)) = s by ring, show 1+(s-(1-η)) = s+η by ring] at h3
  unfold Instance.uniformClock
  rw [← restrict_Ioc_eq_restrict_Icc,
    splitInterval hs (show s ≤ 1 by linarith), Measure.map_add _ _ hm, h1]
  congr 1
  conv_lhs =>
    rw [splitInterval (show s ≤ 1-η by linarith) (by linarith : 1-η ≤ 1),
      Measure.map_add _ _ hm, h2, h3, add_comm]
  exact (splitInterval (show s ≤ s+η by linarith) hu).symm

lemma rotated_unseen {s η : ℝ} (hη : 0 ≤ η) (u x : Fin n → ℝ) (j : Fin n)
    (hj : u j + η < 1) :
    unseen (history Finset.univ x (fun k => rotateAfter s η (u k)) (rotateAfter s η (u j))) ⊆
    unseen (history Finset.univ x u (u j)) := by
  intro k hk
  simp only [unseen, Finset.mem_filter, Finset.mem_univ, true_and, history] at hk ⊢
  by_cases hk': u k < u j
  · have hcmp : rotateAfter s η (u k) < rotateAfter s η (u j) := by
      unfold rotateAfter
      split_ifs <;> linarith
    rw [if_pos hcmp] at hk
    contradiction
  · simp [hk']

theorem forced_rotation (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (z s : ℝ) {lo hi : ℝ} (hz : 0 ≤ z) (hlo : 0 < lo) (hord : lo ≤ hi)
    (x u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    let η := 1 - lo / hi
    (forced Q z hi s).stoppingTime () Finset.univ x (fun j => rotateAfter s η (u j)) ≤
      (forced Q z lo s).stoppingTime () Finset.univ x u + η := by
  let η := 1 - lo / hi
  have hhi := hlo.trans_le hord
  have hη : 0 ≤ η := sub_nonneg.mpr ((div_le_one hhi).mpr hord)
  let π := forced Q z lo s
  let ρ := forced Q z hi s
  let t := π.stoppingTime () Finset.univ x u
  let v := fun j => rotateAfter s η (u j)
  change ρ.stoppingTime () Finset.univ x v ≤ t + η
  by_cases ht : t + η < 1
  · have ht1 : t < 1 := by linarith
    have hm : t ∈ π.stopTimes () Finset.univ x u := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with hbad | hm
    · exact (ne_of_lt ht1 hbad).elim
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
    have huj : u j = t := heq
    have hsmall : u j + η < 1 := by linarith
    have hsubset := rotated_unseen (s := s) hη u x j hsmall
    have hv : v j ≤ t + η := by
      dsimp only [v, rotateAfter]
      split_ifs <;> linarith
    have ha : j ∈ ρ.accepted () Finset.univ x v := by
      apply (ρ.mem_accepted _ _ _ _ _).mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hacc := ((π.mem_accepted _ _ _ _ _).mp hj).2
      simp only [π, ρ, forced, forcedThreshold, Policy.action, cappedHistoryThresholdPolicy,
        decide_eq_true_eq] at hacc ⊢
      refine hacc.imp_right (fun hx => ⟨hx.1, le_trans ?_ hx.2⟩)
      by_cases hsplit : u j ≤ s
      · have hearly : v j = u j := if_pos hsplit
        rw [if_pos hsplit, if_pos (hearly.trans_le hsplit), hearly]
        have hmono := Q.valueThreshold_monotone hQ zero_lt_one hz () (u j) j _ _
          (show j ∈ unseen (history Finset.univ x v (v j)) by simp [history, unseen]) hsubset
        simpa only [v, show rotateAfter s η (u j) = u j from hearly] using hmono
      · have hvj : v j = u j + η :=
          (if_neg hsplit).trans (if_pos (show u j ≤ 1 - η by linarith))
        have hlate : ¬ v j ≤ s := by linarith
        rw [if_neg hsplit, if_neg hlate]
        have hcomp := Q.cappedValueThreshold_shift_comparison hQ none zero_lt_one hlo hord
          (hu j) hsmall.le hsubset j
        simpa only [v, η, Instance.cappedValueThreshold, Option.elim,
          show rotateAfter s (1 - lo / hi) (u j) = u j + (1 - lo / hi) from hvj] using hcomp
    exact (ρ.stoppingTime_le_of_accepted () Finset.univ x v j ha).trans hv
  · exact (ρ.stoppingTime_le_one _ _ _ _).trans (le_of_not_gt ht)

end

end ProphetSecretary.FixedHorizon
