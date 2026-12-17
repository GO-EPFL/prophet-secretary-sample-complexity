import ProphetSecretary.Model.Instance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Rotating independent uniform clocks

Rotation modulo the unit interval preserves the uniform law.
-/
open MeasureTheory Set
namespace ProphetSecretary.Probability

noncomputable def rotateUniformClock (η t : ℝ) : ℝ := if t<1-η then t+η else t-(1-η)

lemma measurable_rotateUniformClock {η : ℝ} : Measurable (rotateUniformClock η) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add_const _) (measurable_id.sub_const _)

lemma rotateUniformClock_cdf {η : ℝ} (hη0 : 0≤η) (hη1 : η≤1) (s : ℝ) :
    Model.Instance.uniformClock.real {t | rotateUniformClock η t≤s}=
      Model.Instance.uniformClock.real (Iic s) := by
  unfold Model.Instance.uniformClock Measure.real
  rw [Measure.restrict_apply (measurableSet_le measurable_rotateUniformClock measurable_const),
    Measure.restrict_apply measurableSet_Iic]
  by_cases hs0 : s<0
  · have h₁ : {t | rotateUniformClock η t≤s}∩Icc (0:ℝ) 1=∅ := by
      ext t
      simp only [mem_inter_iff,mem_setOf_eq,mem_Icc,mem_empty_iff_false,iff_false,not_and]
      intro ht h0 h1
      unfold rotateUniformClock at ht
      split_ifs at ht <;> linarith
    have h₂ : Iic s∩Icc (0:ℝ) 1=∅ := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_empty_iff_false,iff_false]
      rintro ⟨ht,ht0,_⟩
      linarith only [hη0,hη1,ht,ht0,hs0]
    rw [h₁,h₂]
  · have hs0' : 0≤s := le_of_not_gt hs0
    by_cases hs1 : 1≤s
    · have h₁ : {t | rotateUniformClock η t≤s}∩Icc (0:ℝ) 1=Icc 0 1 := by
        ext t
        simp only [mem_inter_iff,mem_setOf_eq,mem_Icc]
        constructor
        · exact And.right
        · intro ht
          refine ⟨?_,ht⟩
          unfold rotateUniformClock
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
      by_cases hhalf : s<η
      · have h₁ : {t | rotateUniformClock η t≤s}∩Icc (0:ℝ) 1=Icc (1-η) (1-η+s) := by
          ext t
          simp only [mem_inter_iff,mem_setOf_eq,mem_Icc]
          unfold rotateUniformClock
          split_ifs with ht <;> constructor
          · rintro ⟨h,h0,h1⟩; linarith only [hη0,hη1,h,h0,hhalf]
          · rintro ⟨h0,h1⟩; linarith only [hη0,hη1,ht,h0]
          · rintro ⟨h,h0,h1⟩; exact ⟨le_of_not_gt ht,by linarith only [hη0,hη1,h]⟩
          · rintro ⟨h0,h1⟩; exact ⟨by linarith only [hη0,hη1,h1],by linarith only [hη0,hη1,h0],by linarith only [hη0,hη1,h1,hhalf]⟩
        rw [h₁,Real.volume_Icc]
        congr 2
        ring
      · have hsH : η≤s := le_of_not_gt hhalf
        have h₁ : {t | rotateUniformClock η t≤s}∩Icc (0:ℝ) 1=Icc (1-η) 1∪Icc 0 (s-η) := by
          ext t
          simp only [mem_inter_iff,mem_setOf_eq,mem_Icc,mem_union]
          unfold rotateUniformClock
          split_ifs <;> constructor
          · intro h; exact Or.inr ⟨h.2.1,by linarith only [hη0,hη1,h.1]⟩
          · rintro (h | h)
            · linarith only [hη0,hη1,h.1,show t<(1-η) from ‹_›]
            · exact ⟨by linarith only [hη0,hη1,h.2],h.1,by linarith only [hη0,hη1,h.2,hs1']⟩
          · intro h; exact Or.inl ⟨le_of_not_gt ‹_›,h.2.2⟩
          · rintro (h | h)
            · exact ⟨by linarith only [hη0,hη1,h.2,hsH],by linarith only [hη0,hη1,h.1],h.2⟩
            · exact ⟨by linarith only [hη0,hη1,h.2,hsH],h.1,by linarith only [hη0,hη1,h.2,hs1']⟩
        have hd : Disjoint (Icc (1-η:ℝ) 1) (Icc 0 (s-η)) := Set.disjoint_left.mpr
          (by intro t ht ht'; linarith only [hη0,hη1,ht.1,ht'.2,hs1'])
        rw [h₁,measure_union hd measurableSet_Icc,Real.volume_Icc,Real.volume_Icc,
          ENNReal.toReal_add (by finiteness) (by finiteness)]
        simp only [ENNReal.toReal_ofReal (by linarith : (0:ℝ)≤1-(1-η)),
          ENNReal.toReal_ofReal (by linarith : 0≤s-η-0),
          ENNReal.toReal_ofReal (by linarith : 0≤s-0)]
        ring

lemma rotateUniformClock_measurePreserving {η : ℝ} (hη0 : 0≤η) (hη1 : η≤1) :
    MeasurePreserving (rotateUniformClock η) Model.Instance.uniformClock Model.Instance.uniformClock := by
  refine ⟨measurable_rotateUniformClock,?_⟩
  haveI : IsProbabilityMeasure (Model.Instance.uniformClock.map (rotateUniformClock η)) :=
    Measure.isProbabilityMeasure_map measurable_rotateUniformClock.aemeasurable
  apply Measure.ext_of_Iic
  intro s
  have h := rotateUniformClock_cdf hη0 hη1 s
  have he : (Model.Instance.uniformClock.map (rotateUniformClock η)).real (Iic s)=
      Model.Instance.uniformClock.real (Iic s) := by
    rw [map_measureReal_apply measurable_rotateUniformClock measurableSet_Iic]
    exact h
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal he).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

end ProphetSecretary.Probability
