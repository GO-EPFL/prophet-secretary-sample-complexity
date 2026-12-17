import ProphetSecretary.Statistics.DiscreteClockConfidence
import ProphetSecretary.Probability.OrderedDurationIndex
import ProphetSecretary.Statistics.PlannerRoundedComparisons

/-! # Coupling true and reported validation records -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

lemma uniformComparison_probability_le {a b δ : ℝ} (hba : b≤a) (hGap : a-b≤δ) :
    Instance.uniformClock.real {u | decide (u≤a)≠decide (u≤b)}≤δ := by
  have hE : {u : ℝ | decide (u≤a)≠decide (u≤b)}=Ioc b a := by
    ext u
    simp only [Set.mem_setOf_eq,mem_Ioc]
    constructor
    · intro hBad
      by_cases hub : u≤b
      · have hua := hub.trans hba
        simp only [hub,hua,decide_true,ne_eq,not_true_eq_false] at hBad
      · refine ⟨lt_of_not_ge hub,?_⟩
        by_contra hua
        simp only [hub,hua,decide_false,ne_eq,not_true_eq_false] at hBad
    · rintro ⟨hu,hua⟩
      have hub : ¬u≤b := not_le.mpr hu
      simp only [hua,hub,decide_true,decide_false]
      decide
  rw [hE]
  exact (uniformClock_halfOpen_interval_le_length b a hba).trans hGap

lemma orderedDurationIndex_eq_of_comparisons {J : ℕ} (t s : Fin (J+1) → ℝ) (u : ℝ)
    (h : ∀ j,decide (u≤t j)=decide (u≤s j)) : orderedDurationIndex t u=orderedDurationIndex s u := by
  unfold orderedDurationIndex
  apply Finset.inf'_congr _ rfl
  intro j _
  have hj := decide_eq_decide.mp (h j)
  by_cases ht : u≤t j
  · simp only [if_pos ht,if_pos (hj.mp ht)]
  · simp only [if_neg ht,if_neg (mt hj.mpr ht)]

lemma discreteRecord_mismatch_probability {Ω : Type*} [MeasurableSpace Ω] {J : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t s : Ω → Fin (J+1) → ℝ)
    (ht : ∀ j,Measurable (fun ω => t ω j)) (hs : ∀ j,Measurable (fun ω => s ω j))
    (δ : ℝ) (hGap : ∀ᵐ ω ∂μ,∀ j,s ω j≤t ω j ∧ t ω j-s ω j≤δ) :
    (μ.prod Instance.uniformClock).real {z | orderedDurationIndex (t z.1) z.2≠
      orderedDurationIndex (s z.1) z.2}≤((J+1:ℕ):ℝ)*δ := by
  let E : Set (Ω × ℝ) := {z | orderedDurationIndex (t z.1) z.2≠orderedDurationIndex (s z.1) z.2}
  have hT := measurable_orderedDurationIndex (fun j => (ht j).comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ))
  have hS := measurable_orderedDurationIndex (fun j => (hs j).comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ))
  have hE : MeasurableSet E := (measurableSet_eq_fun hT hS).compl
  apply product_event_probability_le μ Instance.uniformClock E hE
  filter_upwards [hGap] with ω hω
  change Instance.uniformClock.real {u | orderedDurationIndex (t ω) u≠orderedDurationIndex (s ω) u}≤_
  let F := fun j : Fin (J+1) => {u : ℝ | decide (u≤t ω j)≠decide (u≤s ω j)}
  have hSub : {u | orderedDurationIndex (t ω) u≠orderedDurationIndex (s ω) u}⊆⋃ j,F j := by
    intro u hBad
    by_contra h
    have hEq (j : Fin (J+1)) : decide (u≤t ω j)=decide (u≤s ω j) := by
      by_contra hne
      exact h (Set.mem_iUnion.mpr ⟨j,hne⟩)
    exact hBad (orderedDurationIndex_eq_of_comparisons _ _ _ hEq)
  calc
    _ ≤ Instance.uniformClock.real (⋃ j,F j) := measureReal_mono hSub
    _ ≤ ∑ j : Fin (J+1),Instance.uniformClock.real (F j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (J+1),δ := Finset.sum_le_sum
      (fun j _ => uniformComparison_probability_le (hω j).1 (hω j).2)
    _ = _ := by simp [nsmul_eq_mul]

lemma discreteRecord_array_mismatch_probability {Ω : Type*} [MeasurableSpace Ω] {J m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t s : Ω → Fin (J+1) → ℝ)
    (ht : ∀ j,Measurable (fun ω => t ω j)) (hs : ∀ j,Measurable (fun ω => s ω j))
    (δ : ℝ) (hGap : ∀ᵐ ω ∂μ,∀ j,s ω j≤t ω j ∧ t ω j-s ω j≤δ) :
    (Measure.pi (fun _ : Fin m => μ.prod Instance.uniformClock)).real {z | ∃ l : Fin m,
      orderedDurationIndex (t (z l).1) (z l).2≠orderedDurationIndex (s (z l).1) (z l).2}≤
      (m:ℝ)*(((J+1:ℕ):ℝ)*δ) := by
  let E : Set (Ω × ℝ) := {z | orderedDurationIndex (t z.1) z.2≠orderedDurationIndex (s z.1) z.2}
  have hT := measurable_orderedDurationIndex (fun j => (ht j).comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ))
  have hS := measurable_orderedDurationIndex (fun j => (hs j).comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ))
  have hE : MeasurableSet E := (measurableSet_eq_fun hT hS).compl
  have hOne := discreteRecord_mismatch_probability μ t s ht hs δ hGap
  have hEach (l : Fin m) : (Measure.pi (fun _ : Fin m => μ.prod Instance.uniformClock)).real
      ((fun z => z l) ⁻¹' E)≤((J+1:ℕ):ℝ)*δ :=
    ((measurePreserving_eval (fun _ : Fin m => μ.prod Instance.uniformClock) l).hasLaw.measureReal_eq hE).le.trans hOne
  have hCover : {z : Fin m → Ω × ℝ | ∃ l : Fin m,
      orderedDurationIndex (t (z l).1) (z l).2≠orderedDurationIndex (s (z l).1) (z l).2}=
      ⋃ l : Fin m,(fun z => z l) ⁻¹' E := by ext z; simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_preimage,E]
  rw [hCover]
  calc
    _ ≤ ∑ l : Fin m,(Measure.pi (fun _ : Fin m => μ.prod Instance.uniformClock)).real ((fun z => z l) ⁻¹' E) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _l : Fin m,((J+1:ℕ):ℝ)*δ := Finset.sum_le_sum (fun l _ => hEach l)
    _ = _ := by simp [nsmul_eq_mul]

end ProphetSecretary.Statistics.Calibration
