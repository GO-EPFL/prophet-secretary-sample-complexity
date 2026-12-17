import ProphetSecretary.Model.Instance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Swapping the two clock halves

Translation by one half modulo the unit interval preserves the uniform
law. Each half retains its chronological order.
-/
open MeasureTheory Set
namespace ProphetSecretary.Probability

noncomputable def halfIntervalSwap (t : ℝ) : ℝ := if t<1/2 then t+1/2 else t-1/2

lemma measurable_halfIntervalSwap : Measurable halfIntervalSwap :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add_const _) (measurable_id.sub_const _)

lemma halfIntervalSwap_cdf (s : ℝ) :
    Model.Instance.uniformClock.real {t | halfIntervalSwap t≤s}=
      Model.Instance.uniformClock.real (Iic s) := by
  unfold Model.Instance.uniformClock Measure.real
  rw [Measure.restrict_apply (measurableSet_le measurable_halfIntervalSwap measurable_const),
    Measure.restrict_apply measurableSet_Iic]
  by_cases hs0 : s<0
  · have h₁ : {t | halfIntervalSwap t≤s}∩Icc (0:ℝ) 1=∅ := by
      ext t
      simp only [mem_inter_iff,mem_setOf_eq,mem_Icc,mem_empty_iff_false,iff_false,not_and]
      intro ht h0 h1
      unfold halfIntervalSwap at ht
      split_ifs at ht <;> linarith
    have h₂ : Iic s∩Icc (0:ℝ) 1=∅ := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_empty_iff_false,iff_false]
      rintro ⟨ht,ht0,_⟩
      linarith only [ht,ht0,hs0]
    rw [h₁,h₂]
  · have hs0' : 0≤s := le_of_not_gt hs0
    by_cases hs1 : 1≤s
    · have h₁ : {t | halfIntervalSwap t≤s}∩Icc (0:ℝ) 1=Icc 0 1 := by
        ext t
        simp only [mem_inter_iff,mem_setOf_eq,mem_Icc]
        constructor
        · exact And.right
        · intro ht
          refine ⟨?_,ht⟩
          unfold halfIntervalSwap
          split_ifs <;> linarith [ht.1,ht.2]
      have h₂ : Iic s∩Icc (0:ℝ) 1=Icc 0 1 := by
        ext t
        simp only [mem_inter_iff,mem_Iic,mem_Icc]
        constructor
        · exact And.right
        · intro ht; exact ⟨ht.2.trans hs1,ht⟩
      rw [h₁,h₂]
    · have hs1' : s<1 := lt_of_not_ge hs1
      have h₂ : Iic s∩Icc (0:ℝ) 1=Icc 0 s := by
        ext t
        simp only [mem_inter_iff,mem_Iic,mem_Icc]
        constructor
        · rintro ⟨ht,ht0,ht1⟩; exact ⟨ht0,ht⟩
        · rintro ⟨ht0,ht⟩; exact ⟨ht,ht0,ht.trans hs1'.le⟩
      rw [h₂,Real.volume_Icc]
      by_cases hhalf : s<1/2
      · have h₁ : {t | halfIntervalSwap t≤s}∩Icc (0:ℝ) 1=Icc (1/2) (1/2+s) := by
          ext t
          simp only [mem_inter_iff,mem_setOf_eq,mem_Icc]
          unfold halfIntervalSwap
          split_ifs with ht <;> constructor
          · rintro ⟨h,h0,h1⟩; linarith only [h,h0,hhalf]
          · rintro ⟨h0,h1⟩; linarith only [ht,h0]
          · rintro ⟨h,h0,h1⟩; exact ⟨le_of_not_gt ht,by linarith only [h]⟩
          · rintro ⟨h0,h1⟩; exact ⟨by linarith only [h1],by linarith only [h0],by linarith only [h1,hhalf]⟩
        rw [h₁,Real.volume_Icc]
        congr 2
        ring
      · have hsH : 1/2≤s := le_of_not_gt hhalf
        have h₁ : {t | halfIntervalSwap t≤s}∩Icc (0:ℝ) 1=Icc (1/2) 1∪Icc 0 (s-1/2) := by
          ext t
          simp only [mem_inter_iff,mem_setOf_eq,mem_Icc,mem_union]
          unfold halfIntervalSwap
          split_ifs <;> constructor
          · intro h; exact Or.inr ⟨h.2.1,by linarith only [h.1]⟩
          · rintro (h | h)
            · linarith only [h.1,show t<1/2 from ‹_›]
            · exact ⟨by linarith only [h.2],h.1,by linarith only [h.2,hs1']⟩
          · intro h; exact Or.inl ⟨le_of_not_gt ‹_›,h.2.2⟩
          · rintro (h | h)
            · exact ⟨by linarith only [h.2,hsH],by linarith only [h.1],h.2⟩
            · exact ⟨by linarith only [h.2,hsH],h.1,by linarith only [h.2,hs1']⟩
        have hd : Disjoint (Icc (1/2:ℝ) 1) (Icc 0 (s-1/2)) := Set.disjoint_left.mpr
          (by intro t ht ht'; linarith only [ht.1,ht'.2,hs1'])
        rw [h₁,measure_union hd measurableSet_Icc,Real.volume_Icc,Real.volume_Icc,
          ENNReal.toReal_add (by finiteness) (by finiteness)]
        simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1-1/2),
          ENNReal.toReal_ofReal (by linarith : 0≤s-1/2-0),
          ENNReal.toReal_ofReal (by linarith : 0≤s-0)]
        ring

lemma halfIntervalSwap_measurePreserving :
    MeasurePreserving halfIntervalSwap Model.Instance.uniformClock Model.Instance.uniformClock := by
  refine ⟨measurable_halfIntervalSwap,?_⟩
  haveI : IsProbabilityMeasure (Model.Instance.uniformClock.map halfIntervalSwap) :=
    Measure.isProbabilityMeasure_map measurable_halfIntervalSwap.aemeasurable
  apply Measure.ext_of_Iic
  intro s
  have h := halfIntervalSwap_cdf s
  have he : (Model.Instance.uniformClock.map halfIntervalSwap).real (Iic s)=
      Model.Instance.uniformClock.real (Iic s) := by
    rw [map_measureReal_apply measurable_halfIntervalSwap measurableSet_Iic]
    exact h
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal he).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

lemma halfIntervalSwap_involutive {t : ℝ} (ht : t∈Ico (0:ℝ) 1) :
    halfIntervalSwap (halfIntervalSwap t)=t := by
  unfold halfIntervalSwap
  by_cases h : t<1/2
  · rw [if_pos h,if_neg (by linarith only [ht.1])]
    ring
  · rw [if_neg h,if_pos (by linarith only [ht.2])]
    ring

lemma halfIntervalSwap_mem {t : ℝ} (ht : t∈Ico (0:ℝ) 1) :
    halfIntervalSwap t∈Ico (0:ℝ) 1 := by
  unfold halfIntervalSwap
  split_ifs <;> constructor <;> linarith [ht.1,ht.2]

end ProphetSecretary.Probability
