import ProphetSecretary.FixedHorizon.ValidationLaw
import ProphetSecretary.Statistics.ParameterizedValidation
import ProphetSecretary.Probability.FourthMoment

/-! # Signed calibration inequalities and moments on the learner's data -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

def error (P : Instance n) (ν : Measure S) (F : Family n m J S)
    (target : Reservoir n m × T → ℝ) (hm : 0 < m)
    (hρ : ∀ p, target p ∈ Ioc (0:ℝ) 1) (w : Offline n m T S) :=
  discreteValidationError (P.worldLaw ν) (times F w.1) hm (target (w.1,w.2.1))
    (hρ (w.1,w.2.1)) w.2.2

lemma duration_eq (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Family n m J S) (q : Reservoir n m) (j : Fin (J+1)) :
    duration P ν F q j =
      ∫ ω : World n S, (F j).stoppingTime (q,ω.2.2) Finset.univ ω.1 ω.2.1 ∂P.worldLaw ν := by
  apply integral_congr_ae
  filter_upwards [P.world_clocks_mem_unitInterval ν] with ω hu
  unfold times
  rw [show (fun i => unitRamp (ω.2.1 i)) = ω.2.1 from funext fun i => unitRamp_eq (hu i)]

lemma error_measurable (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target)
    (hm : 0 < m) (hρ : ∀ p, target p ∈ Ioc (0:ℝ) 1) :
    Measurable (error P ν F target hm hρ) := by
  let f := fun p : Reservoir n m × T => times F p.1
  have hf (j : Fin (J+1)) :
      Measurable (fun p : (Reservoir n m × T) × World n S => f p.1 p.2 j) :=
    measurable_times F hF measurable_fst.fst measurable_snd j
  have h := measurable_parameterized_discreteValidationError (P.worldLaw ν) f hf hm target ht hρ
  have hp : Measurable (fun w : Offline n m T S => ((w.1,w.2.1),w.2.2)) := by fun_prop
  have hh := h.comp hp
  convert hh using 1
  funext w
  rfl

lemma error_abs_le_one (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν]
    (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (hm : 0 < m) (hρ : ∀ p, target p ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ w ∂law P νT ν m, |error P ν F target hm hρ w| ≤ 1 := by
  filter_upwards [tags_mem P νT ν] with w hw
  exact discreteValidationError_abs_le_one (P.worldLaw ν) (times F w.1)
    (measurable_times F hF measurable_const measurable_id) hm _ (hρ _) w.2.2 hw

theorem error_moments (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν]
    (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target)
    (hm : 0 < m) (hρ : ∀ p, target p ∈ Ioc (0:ℝ) 1) :
    let e := error P ν F target hm hρ
    let D := law P νT ν m
    |∫ w, e w ∂D| ≤ 1/((m:ℝ)+1) ∧ (∫ w, (e w)^2 ∂D) ≤ 2/(m:ℝ) := by
  letI := P.reservoirLaw_probability m
  let f := fun p : Reservoir n m × T => times F p.1
  have hf (j : Fin (J+1)) :
      Measurable (fun p : (Reservoir n m × T) × World n S => f p.1 p.2 j) :=
    measurable_times F hF measurable_fst.fst measurable_snd j
  have h := parameterized_discreteValidationError_moments ((P.reservoirLaw m).prod νT)
    (P.worldLaw ν) f hf hm target ht hρ
  have hmp := measurePreserving_prodAssoc (P.reservoirLaw m) νT (auxLaw P ν m)
  have hm' := error_measurable P ν F target hF ht hm hρ
  dsimp only [law]
  rw [← hmp.hasLaw.integral_comp hm'.aestronglyMeasurable,
    ← hmp.hasLaw.integral_comp (hm'.pow_const 2).aestronglyMeasurable]
  exact h

def Ordered (F : Family n m J S) : Prop :=
  ∀ j j', j ≤ j' → ∀ (r : Reservoir n m × S) (x u : Fin n → ℝ),
    (F j).stoppingTime r Finset.univ x u ≤ (F j').stoppingTime r Finset.univ x u

omit [MeasurableSpace T] in
theorem rank_bounds (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (hord : Ordered F)
    (hm : 0 < m) (hρ : ∀ p, target p ∈ Ioc (0:ℝ) 1) (hy : ∀ p,target p ≤ 3/4)
    (grid : Fin (J+1) → ℝ) (hg : Monotone grid)
    {z₀ δ : ℝ} (hz₀ : z₀ ∈ Icc (grid 0) (grid (Fin.last J))) (hδ : 0 ≤ δ)
    (w : Offline n m T S) (hv : ∀ l,(w.2.2 l).2 ∈ Icc (0:ℝ) 1)
    (hAdj : ∀ j : Fin J, duration P ν F w.1 j.succ - duration P ν F w.1 j.castSucc ≤ δ)
    (hLast : 7/8 ≤ duration P ν F w.1 (Fin.last J)) :
    let T' := duration P ν F w.1 (selected F target w)
    let Z := coefficient F target grid w
    let y := target (w.1,w.2.1)
    let e := error P ν F target hm hρ w
    y + e - δ - 8*e^2 ≤ T' ∧ (Z-z₀)*(T'-(y+e)) ≤ (grid (Fin.last J)-grid 0)*δ ∧
      (T' ≤ y+e ∨ Z = grid 0) := by
  have hmeas (j : Fin (J+1)) : Measurable (fun ω => times F w.1 ω j) :=
    measurable_times F hF measurable_const measurable_id j
  have hmono (ω : World n S) : Monotone (times F w.1 ω) := fun _ _ hj => hord _ _ hj _ _ _
  have h := rank_signed_bounds (P.worldLaw ν) (times F w.1) hmeas hmono (times_range F w.1)
    grid hg hz₀ hδ hAdj hLast hm (hρ (w.1,w.2.1)) (hy _) w.2.2 hv
  refine ⟨h.1,h.2,?_⟩
  rcases selected_rank_cases (P.worldLaw ν) (times F w.1) hmeas hmono (times_range F w.1)
    grid hg hAdj hLast hm (hρ (w.1,w.2.1)) w.2.2 hv with h|h|h
  · exact Or.inr h.1
  · exact Or.inl h.2.1
  · exact Or.inl h.2.1

end

end ProphetSecretary.FixedHorizon.Validation
