import ProphetSecretary.Probability.UniformRanks
import ProphetSecretary.Probability.OrderStatisticBounds
import ProphetSecretary.Probability.OrderCDFUniform

/-!
# Mean of a uniform order statistic

The `r`-th smallest sample is tested against one fresh uniform clock.
The rank of that fresh identity is uniform, so Fubini gives the exact
mean `r/(m+1)` without a density calculation.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Probability
open ProphetSecretary.Model

noncomputable def uniformQuantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) (a : Fin m → ℝ) : ℝ :=
  sampleOrderStatistic (m+1-r) (by omega) (by simpa using (show m+1-r≤m by omega)) a

lemma measurable_uniformQuantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    Measurable (uniformQuantile m r hr0 hrm) := measurable_sampleOrderStatistic (m+1-r) (by omega) (by simpa using (show m+1-r≤m by omega))

lemma uniformQuantile_mem_unit (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    ∀ᵐ a ∂Instance.clocksLaw m,uniformQuantile m r hr0 hrm a∈Icc (0:ℝ) 1 := by
  filter_upwards [Instance.clocks_mem_unitInterval (n:=m)] with a ha
  obtain ⟨i,hi⟩ := sampleOrderStatistic_attained (m+1-r) (by omega) (by simpa using (show m+1-r≤m by omega)) a
  change sampleOrderStatistic _ _ _ a∈Icc (0:ℝ) 1
  rw [hi]
  exact ha i

lemma integrable_uniformQuantile_pow (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) (p : ℕ) :
    Integrable (fun a => uniformQuantile m r hr0 hrm a^p) (Instance.clocksLaw m) := by
  apply Integrable.of_bound ((measurable_uniformQuantile m r hr0 hrm).pow_const p).aestronglyMeasurable 1
  filter_upwards [uniformQuantile_mem_unit m r hr0 hrm] with a ha
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.1 p)]
  exact pow_le_one₀ ha.1 ha.2

lemma freshClock_rank_iff_quantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) (t : ℝ) (a : Fin m → ℝ) :
    clockRank (Fin.cons t a) 0<r ↔ t≤uniformQuantile m r hr0 hrm a := by
  have hRank : clockRank (Fin.cons t a) 0=(Finset.univ.filter fun i => a i<t).card := by
    have hs (x : Fin (m+1) → ℝ) (i : Fin (m+1)) : clockRank x i=∑ j : Fin (m+1),if x j<x i then (1:ℕ) else 0 := by simp only [clockRank,Finset.sum_boole,Nat.cast_id]
    rw [hs,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,lt_self_iff_false,ite_false,zero_add,Finset.sum_boole,Nat.cast_id]
  rw [hRank,uniformQuantile,le_sampleOrderStatistic_iff]
  have hComp := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m))) (fun j => t≤a j)
  simp only [Finset.card_univ,Fintype.card_fin,not_le] at hComp
  omega

lemma uniformClock_cons_measurePreserving (m : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin m → ℝ) => Fin.cons z.1 z.2)
      (Instance.uniformClock.prod (Instance.clocksLaw m)) (Instance.clocksLaw (m+1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => Instance.uniformClock) 0).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0)
  convert h using 1
  · funext z
    ext i
    cases i using Fin.cases <;> rfl
  · rfl
  · rfl

/-- Exact first moment of the `r`-th smallest of `m` independent uniforms. -/
theorem integral_uniformQuantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    (∫ a,uniformQuantile m r hr0 hrm a ∂Instance.clocksLaw m)=(r:ℝ)/((m:ℝ)+1) := by
  let f : (Fin (m+1) → ℝ) → ℝ := fun u => if clockRank u 0<r then 1 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt (measurable_clockRank 0) measurable_const) measurable_const measurable_const
  have hp := uniformClock_cons_measurePreserving m
  have hI : Integrable (fun z : ℝ × (Fin m → ℝ) => f (Fin.cons z.1 z.2))
      (Instance.uniformClock.prod (Instance.clocksLaw m)) := Integrable.of_bound
    (hf.comp hp.measurable).aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun z => by dsimp [f]; split_ifs <;> norm_num))
  have hMap := integral_map (μ:=Instance.uniformClock.prod (Instance.clocksLaw m)) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at hMap
  calc
    _ = ∫ z : ℝ × (Fin m → ℝ),f (Fin.cons z.1 z.2) ∂Instance.uniformClock.prod (Instance.clocksLaw m) := by
      rw [integral_prod_symm _ hI]
      apply integral_congr_ae
      filter_upwards [uniformQuantile_mem_unit m r hr0 hrm] with a ha
      simp only [f]
      simp_rw [freshClock_rank_iff_quantile m r hr0 hrm]
      have he : (∫ t,if t≤uniformQuantile m r hr0 hrm a then (1:ℝ) else 0 ∂Instance.uniformClock)=
          Instance.uniformClock.real (Iic (uniformQuantile m r hr0 hrm a)) := by
        simpa only [Set.indicator_apply,mem_Iic,Pi.one_apply] using
          integral_indicator_one (μ:=Instance.uniformClock) (measurableSet_Iic (a:=uniformQuantile m r hr0 hrm a))
      rw [he,uniformClock_lowerCDF,min_eq_left ha.2,max_eq_left ha.1]
    _ = ∫ u,f u ∂Instance.clocksLaw (m+1) := hMap.symm
    _ = _ := by simpa only [Nat.cast_add,Nat.cast_one] using integral_clockRank_cutoff (0 : Fin (m+1)) (show r≤m+1 by omega)

end ProphetSecretary.Probability
