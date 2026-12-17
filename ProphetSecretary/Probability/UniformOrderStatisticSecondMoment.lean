import ProphetSecretary.Probability.UniformOrderStatisticMean
import ProphetSecretary.Probability.UniformRankPairs

/-!
# Second moment of a uniform order statistic

Two fresh uniforms both lie below the empirical quantile exactly when
the corresponding two identities lie among the first `r+1` clocks.
Fubini and the pair-rank probability give the exact second moment.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Probability
open ProphetSecretary.Model

lemma clockRank_cons_zero (t : ℝ) {m : ℕ} (a : Fin m → ℝ) :
    clockRank (Fin.cons t a) 0=(Finset.univ.filter fun i => a i<t).card := by
  have hs (x : Fin (m+1) → ℝ) (i : Fin (m+1)) : clockRank x i=∑ j : Fin (m+1),if x j<x i then (1:ℕ) else 0 := by
    simp only [clockRank,Finset.sum_boole,Nat.cast_id]
  rw [hs,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,lt_self_iff_false,ite_false,zero_add,Finset.sum_boole,Nat.cast_id]


lemma twoFreshClocks_rank_iff (m r : ℕ) (hr0 : 0<r) (hrm : r≤m)
    (t s : ℝ) (hts : t≠s) (a : Fin m → ℝ) :
    rankPairIndicator (r+1) (0 : Fin (m+2)) 1 (Fin.cons t (Fin.cons s a))=
      if t≤uniformQuantile m r hr0 hrm a ∧ s≤uniformQuantile m r hr0 hrm a then 1 else 0 := by
  let Ct := (Finset.univ.filter fun i : Fin m => a i<t).card
  let Cs := (Finset.univ.filter fun i : Fin m => a i<s).card
  have h0 : clockRank (Fin.cons t (Fin.cons s a)) 0=(if s<t then 1 else 0)+Ct := by
    rw [clockRank_cons_zero]
    have he : (Finset.univ.filter fun i : Fin (m+1) => (Fin.cons s a : Fin (m+1) → ℝ) i<t).card=
        ∑ i : Fin (m+1),if (Fin.cons s a : Fin (m+1) → ℝ) i<t then (1:ℕ) else 0 := by simp only [Finset.sum_boole,Nat.cast_id]
    rw [he,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Finset.sum_boole,Nat.cast_id,Ct]
  have h1 : clockRank (Fin.cons t (Fin.cons s a)) 1=(if t<s then 1 else 0)+Cs := by
    have hs (x : Fin (m+2) → ℝ) (i : Fin (m+2)) : clockRank x i=∑ j : Fin (m+2),if x j<x i then (1:ℕ) else 0 := by simp only [clockRank,Finset.sum_boole,Nat.cast_id]
    have hVal : (Fin.cons t (Fin.cons s a) : Fin (m+2) → ℝ) (1 : Fin (m+2))=s := rfl
    rw [hs,Fin.sum_univ_succ,Fin.sum_univ_succ]
    rw [hVal]
    simp only [Fin.cons_zero,Fin.cons_succ,Finset.sum_boole,Nat.cast_id,Cs,lt_self_iff_false,ite_false,zero_add]
  have hQt : Ct<r ↔ t≤uniformQuantile m r hr0 hrm a := by
    change (Finset.univ.filter fun i : Fin m => a i<t).card<r ↔ _
    rw [← clockRank_cons_zero]
    exact freshClock_rank_iff_quantile m r hr0 hrm t a
  have hQs : Cs<r ↔ s≤uniformQuantile m r hr0 hrm a := by
    change (Finset.univ.filter fun i : Fin m => a i<s).card<r ↔ _
    rw [← clockRank_cons_zero]
    exact freshClock_rank_iff_quantile m r hr0 hrm s a
  have h01 : (0 : Fin (m+2))≠1 := by intro h; have hv := congrArg Fin.val h; norm_num at hv
  have he : rankPairIndicator (r+1) (0 : Fin (m+2)) 1 (Fin.cons t (Fin.cons s a))=
      if clockRank (Fin.cons t (Fin.cons s a)) 0<r+1 ∧ clockRank (Fin.cons t (Fin.cons s a)) 1<r+1 then 1 else 0 := by simp [rankPairIndicator,h01]
  rw [he]
  simp only [h0,h1,← hQt,← hQs]
  congr 1
  apply propext
  rcases lt_or_gt_of_ne hts with h | h
  · have hCount : Ct≤Cs := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans h⟩
    simp only [not_lt.mpr h.le,if_false,h,if_true,zero_add]
    omega
  · have hCount : Cs≤Ct := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans h⟩
    simp only [h,if_true,not_lt.mpr h.le,if_false,zero_add]
    omega

lemma uniformClock_cons_two_measurePreserving (m : ℕ) :
    MeasurePreserving (fun z : (ℝ × ℝ) × (Fin m → ℝ) => Fin.cons z.1.1 (Fin.cons z.1.2 z.2))
      ((Instance.uniformClock.prod Instance.uniformClock).prod (Instance.clocksLaw m)) (Instance.clocksLaw (m+2)) :=
  (uniformClock_cons_measurePreserving (m+1)).comp
    (((MeasurePreserving.id Instance.uniformClock).prod (uniformClock_cons_measurePreserving m)).comp
      (measurePreserving_prodAssoc Instance.uniformClock Instance.uniformClock (Instance.clocksLaw m)))

/-- Exact second moment of the `r`-th smallest uniform sample. -/
theorem integral_uniformQuantile_sq (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    (∫ a,uniformQuantile m r hr0 hrm a^2 ∂Instance.clocksLaw m)=
      (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2)) := by
  let f := rankPairIndicator (r+1) (0 : Fin (m+2)) 1
  have hf : Measurable f := measurable_rankPairIndicator _ _ _
  have hp := uniformClock_cons_two_measurePreserving m
  have hI : Integrable (fun z : (ℝ × ℝ) × (Fin m → ℝ) => f (Fin.cons z.1.1 (Fin.cons z.1.2 z.2)))
      ((Instance.uniformClock.prod Instance.uniformClock).prod (Instance.clocksLaw m)) :=
    Integrable.of_bound (hf.comp hp.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun z => by unfold f rankPairIndicator; split_ifs <;> norm_num))
  have hMap := integral_map (μ := (Instance.uniformClock.prod Instance.uniformClock).prod (Instance.clocksLaw m)) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at hMap
  calc
    _ = ∫ z : (ℝ × ℝ) × (Fin m → ℝ),f (Fin.cons z.1.1 (Fin.cons z.1.2 z.2))
        ∂(Instance.uniformClock.prod Instance.uniformClock).prod (Instance.clocksLaw m) := by
      rw [integral_prod_symm _ hI]
      apply integral_congr_ae
      filter_upwards [uniformQuantile_mem_unit m r hr0 hrm] with a ha
      have hneq : ∀ᵐ z : ℝ × ℝ ∂Instance.uniformClock.prod Instance.uniformClock,z.1≠z.2 := by
        apply (Measure.ae_prod_iff_ae_ae (p:=fun z : ℝ × ℝ => z.1≠z.2) (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
        exact Filter.Eventually.of_forall (fun t => Instance.uniformClock.ae_ne t |>.mono (fun s hs => Ne.symm hs))
      have he := integral_congr_ae (hneq.mono (fun z hz => twoFreshClocks_rank_iff m r hr0 hrm z.1 z.2 hz a))
      rw [he]
      have hRect : (∫ z : ℝ × ℝ,if z.1≤uniformQuantile m r hr0 hrm a ∧ z.2≤uniformQuantile m r hr0 hrm a then (1:ℝ) else 0
          ∂Instance.uniformClock.prod Instance.uniformClock)=
          (Instance.uniformClock.prod Instance.uniformClock).real (Iic (uniformQuantile m r hr0 hrm a) ×ˢ Iic (uniformQuantile m r hr0 hrm a)) := by
        simpa only [Set.indicator_apply,mem_prod,mem_Iic,Pi.one_apply] using
          integral_indicator_one (μ:=Instance.uniformClock.prod Instance.uniformClock) (measurableSet_Iic.prod measurableSet_Iic)
      rw [hRect,measureReal_prod_prod,uniformClock_lowerCDF,min_eq_left ha.2,max_eq_left ha.1,pow_two]
    _ = ∫ u,f u ∂Instance.clocksLaw (m+2) := hMap.symm
    _ = _ := by
      have h01 : (0 : Fin (m+2))≠1 := by intro h; have hv := congrArg Fin.val h; norm_num at hv
      have h := integral_rankPairIndicator (0 : Fin (m+2)) 1 h01 (show r+1≤m+2 by omega)
      convert h using 1
      push_cast
      ring

end ProphetSecretary.Probability
