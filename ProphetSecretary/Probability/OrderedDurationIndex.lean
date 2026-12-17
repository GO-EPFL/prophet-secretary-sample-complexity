import ProphetSecretary.Model.Outcome
import ProphetSecretary.Probability.OrderCDFUniform

/-!
# Validation indices from ordered reported durations

One fresh uniform is compared with the complete ordered duration vector.
The first crossing, or the last sentinel when there is no crossing, is
the recorded validation index. Its cumulative probability is exactly
the corresponding mean reported duration.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.Probability
variable {J : ℕ}

noncomputable def orderedDurationIndex (t : Fin (J+1) → ℝ) (u : ℝ) : Fin (J+2) :=
  Finset.univ.inf' ⟨0,Finset.mem_univ _⟩
    (fun j => if u≤t j then j.castSucc else Fin.last (J+1))

lemma orderedDurationIndex_le_iff (t : Fin (J+1) → ℝ) (ht : Monotone t)
    (u : ℝ) (j : Fin (J+1)) :
    orderedDurationIndex t u≤j.castSucc ↔ u≤t j := by
  constructor
  · intro h
    obtain ⟨k,_hk,he⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Fin (J+1)))) ⟨0,Finset.mem_univ _⟩
      (fun k => if u≤t k then k.castSucc else Fin.last (J+1))
    change Finset.univ.inf' _ _≤_ at h
    rw [he] at h
    split_ifs at h with hk
    · exact hk.trans (ht (by exact_mod_cast h))
    · have hj := j.isLt
      have hh : J+1≤j.val := h
      omega
  · intro h
    have hInf := Finset.inf'_le
      (fun k : Fin (J+1) => if u≤t k then k.castSucc else Fin.last (J+1)) (Finset.mem_univ j)
    simpa only [orderedDurationIndex,if_pos h] using hInf

lemma measurable_orderedDurationIndex {Ω : Type*} [MeasurableSpace Ω]
    {t : Ω → Fin (J+1) → ℝ} {u : Ω → ℝ}
    (ht : ∀ j,Measurable (fun ω => t ω j)) (hu : Measurable u) :
    Measurable (fun ω => orderedDurationIndex (t ω) (u ω)) := by
  have hm : Measurable ((Finset.univ : Finset (Fin (J+1))).inf' ⟨0,Finset.mem_univ _⟩
      (fun j (ω : Ω) => if u ω≤t ω j then j.castSucc else Fin.last (J+1))) :=
    Finset.inf'_induction ⟨0,Finset.mem_univ _⟩ _
      (fun _f hf _g hg => hf.inf hg)
      (fun j _ => measurable_const.ite (measurableSet_le hu (ht j)) measurable_const)
  convert hm using 1
  funext ω
  simp only [orderedDurationIndex,Finset.inf'_apply]

/-- The uniform comparison coin is independent of the validation
profile, as witnessed by the product law. -/
theorem orderedDurationIndex_cdf {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (hm : ∀ j,Measurable (fun y => t y j))
    (ht : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1)
    (j : Fin (J+1)) :
    (μ.prod Model.Instance.uniformClock).real
      {z | orderedDurationIndex (t z.1) z.2≤j.castSucc}=∫ y,t y j ∂μ := by
  have hSet : {z : Y × ℝ | orderedDurationIndex (t z.1) z.2≤j.castSucc}=
      {z | z.2≤t z.1 j} := by
    ext z
    exact orderedDurationIndex_le_iff (t z.1) (ht z.1) z.2 j
  rw [hSet]
  have hE : MeasurableSet {z : Y × ℝ | z.2≤t z.1 j} :=
    measurableSet_le measurable_snd ((hm j).comp measurable_fst)
  have hI : Integrable (fun z : Y × ℝ => if z.2≤t z.1 j then (1:ℝ) else 0)
      (μ.prod Model.Instance.uniformClock) := by
    apply Integrable.of_bound (Measurable.ite hE measurable_const measurable_const).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by split_ifs <;> norm_num)
  have hInd : (∫ z : Y × ℝ,if z.2≤t z.1 j then (1:ℝ) else 0 ∂μ.prod Model.Instance.uniformClock)=
      (μ.prod Model.Instance.uniformClock).real {z | z.2≤t z.1 j} := by
    simpa only [Set.indicator_apply,Pi.one_apply,Set.mem_setOf_eq] using
      integral_indicator_one (μ := μ.prod Model.Instance.uniformClock) hE
  rw [← hInd,integral_prod _ hI]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change (∫ u : ℝ,if u≤t y j then (1:ℝ) else 0 ∂Model.Instance.uniformClock)=t y j
    have h : (∫ u : ℝ,if u≤t y j then (1:ℝ) else 0 ∂Model.Instance.uniformClock)=
        Model.Instance.uniformClock.real (Iic (t y j)) := by
      simpa only [Set.indicator_apply,Set.mem_Iic,Pi.one_apply] using
        integral_indicator_one (μ := Model.Instance.uniformClock) (measurableSet_Iic (a := t y j))
    rw [h,uniformClock_lowerCDF,min_eq_left (hRange y j).2,max_eq_left (hRange y j).1])

end ProphetSecretary.Probability
