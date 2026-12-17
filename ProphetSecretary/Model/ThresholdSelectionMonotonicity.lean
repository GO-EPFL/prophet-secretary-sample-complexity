import ProphetSecretary.Model.ThresholdDurationMonotonicity
import ProphetSecretary.Model.ValueTransform

/-!
# Candidate selection under fixed Markov thresholds

Changing the candidate's value leaves all other potential actions unchanged.
The candidate's selection indicator is therefore increasing in that value,
while the stopping time is decreasing. The same facts hold after any
coordinatewise increasing display transformation.
-/
open Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

lemma thresholdPolicy.action_update_other
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) (i j : Fin n)
    (hji : j≠i) (a b : ℝ) :
    (thresholdPolicy θ).action r D (Function.update x i a) u j=
      (thresholdPolicy θ).action r D (Function.update x i b) u j := by
  simp only [Policy.action,thresholdPolicy,Function.update_of_ne hji]
  rw [unseen_history_values D (Function.update x i a) (Function.update x i b) u (u j)]

lemma thresholdPolicy.selects_mono_candidate
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) (i : Fin n)
    {a b : ℝ} (hab : a≤b)
    (hi : (thresholdPolicy θ).Selects r D (Function.update x i a) u i) :
    (thresholdPolicy θ).Selects r D (Function.update x i b) u i := by
  let π := thresholdPolicy θ
  have hAccepted : i∈π.accepted r D (Function.update x i b) u :=
    thresholdPolicy.accepted_mono_values θ r D _ _ u (fun j => by
      by_cases hji : j=i
      · subst j; simpa only [Function.update_self] using hab
      · simp only [Function.update_of_ne hji,le_refl]) hi.1
  refine ⟨hAccepted,le_antisymm ?_ (π.stoppingTime_le_of_accepted _ _ _ _ _ hAccepted)⟩
  apply (π.le_stoppingTime_iff r D (Function.update x i b) u (u i)).mpr
  refine ⟨hi.2.trans_le (π.stoppingTime_le_one _ _ _ _),?_⟩
  intro j hj
  by_cases hji : j=i
  · exact hji ▸ le_rfl
  · have hold : j∈π.accepted r D (Function.update x i a) u := by
      apply (π.mem_accepted r D (Function.update x i a) u j).mpr
      obtain ⟨hjD,hact⟩ := (π.mem_accepted r D (Function.update x i b) u j).mp hj
      exact ⟨hjD,(thresholdPolicy.action_update_other θ r D x u i j hji a b).trans hact⟩
    exact hi.2.trans_le (π.stoppingTime_le_of_accepted _ _ _ _ _ hold)

lemma thresholdPolicy.actualSelects_mono_candidate
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) (i : Fin n)
    {a b : ℝ} (hab : a≤b)
    (hi : (thresholdPolicy θ).ActualSelects r D (Function.update x i a) u i) :
    (thresholdPolicy θ).ActualSelects r D (Function.update x i b) u i := by
  have hSel := thresholdPolicy.selects_mono_candidate θ r D x u i hab hi.1
  refine ⟨hSel,?_⟩
  intro j hj
  by_cases hji : j=i
  · exact hji ▸ le_rfl
  · have hjOld : j∈(thresholdPolicy θ).accepted r D (Function.update x i a) u := by
      obtain ⟨hD,hact⟩ := ((thresholdPolicy θ).mem_accepted r D _ u j).mp hj.1
      exact ((thresholdPolicy θ).mem_accepted r D _ u j).mpr
        ⟨hD,(thresholdPolicy.action_update_other θ r D x u i j hji a b).trans hact⟩
    exact hi.2 j ⟨hjOld,hj.2.trans (hSel.2.symm.trans hi.1.2)⟩

lemma thresholdPolicy.selectionIndicator_mono_candidate
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) (i : Fin n)
    :
    Monotone (fun a => if (thresholdPolicy θ).ActualSelects r D (Function.update x i a) u i
      then (1:ℝ) else 0) := by
  intro a b hab
  dsimp only
  by_cases hi : (thresholdPolicy θ).ActualSelects r D (Function.update x i a) u i
  · rw [if_pos hi,if_pos (thresholdPolicy.actualSelects_mono_candidate θ r D x u i hab hi)]
  · rw [if_neg hi]
    split_ifs <;> norm_num

lemma transform_update_candidate (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    (fun j => f j ((Function.update x i a) j))=
      Function.update (fun j => f j (x j)) i (f i a) := by
  funext j
  by_cases hji : j=i
  · subst j; simp only [Function.update_self]
  · simp only [Function.update_of_ne hji]

lemma thresholdPolicy.display_stoppingTime_antitone_candidate
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i,Monotone (f i))
    (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) (i : Fin n) :
    Antitone (fun a => ((thresholdPolicy θ).pullbackValuesBy id (fun _ => f)).stoppingTime
      r D (Function.update x i a) u) := by
  intro a b hab
  simp only [Policy.pullbackValuesBy_stoppingTime,id_eq,transform_update_candidate]
  exact thresholdPolicy.stoppingTime_antitone_candidateValue θ r D _ u i (hf i hab)

lemma thresholdPolicy.display_selectionIndicator_mono_candidate
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i,Monotone (f i))
    (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) (i : Fin n)
    :
    Monotone (fun a => if ((thresholdPolicy θ).pullbackValuesBy id (fun _ => f)).ActualSelects
      r D (Function.update x i a) u i then (1:ℝ) else 0) := by
  intro a b hab
  simp only [Policy.pullbackValuesBy_actualSelects_iff,id_eq,transform_update_candidate]
  exact thresholdPolicy.selectionIndicator_mono_candidate θ r D _ u i (hf i hab)

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

/-- A candidate-selection disagreement stops the accepting execution exactly
at that candidate's clock, and leaves the other execution active. -/
theorem thresholdPolicy.candidate_disagreement_duration
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (r : Seed) (D : Finset (Fin n)) (x u : Fin n → ℝ) (i : Fin n) (a b : ℝ)
    (hDis : (thresholdPolicy θ).ActualSelects r D (Function.update x i a) u i ≠
      (thresholdPolicy θ).ActualSelects r D (Function.update x i b) u i) :
    |(thresholdPolicy θ).stoppingTime r D (Function.update x i a) u-
      (thresholdPolicy θ).stoppingTime r D (Function.update x i b) u|=
    (if (thresholdPolicy θ).ActualSelects r D (Function.update x i a) u i then
      (thresholdPolicy θ).stoppingTime r D (Function.update x i b) u else
      (thresholdPolicy θ).stoppingTime r D (Function.update x i a) u)-u i := by
  let π := thresholdPolicy θ
  rcases le_total a b with hab | hba
  · have hNo : ¬π.ActualSelects r D (Function.update x i a) u i := by
      intro ha
      exact hDis (propext ⟨fun _ => thresholdPolicy.actualSelects_mono_candidate θ r D x u i hab ha,
        fun _ => ha⟩)
    have hYes : π.ActualSelects r D (Function.update x i b) u i := by
      by_contra hb
      exact hDis (propext ⟨fun ha => (hNo ha).elim,fun h => (hb h).elim⟩)
    rw [if_neg hNo,← hYes.1.2,abs_of_nonneg (sub_nonneg.mpr
      (hYes.1.2.trans_le (thresholdPolicy.stoppingTime_antitone_candidateValue θ r D x u i hab)))]
  · have hNo : ¬π.ActualSelects r D (Function.update x i b) u i := by
      intro hb
      exact hDis (propext ⟨fun _ => hb,fun _ => thresholdPolicy.actualSelects_mono_candidate θ r D x u i hba hb⟩)
    have hYes : π.ActualSelects r D (Function.update x i a) u i := by
      by_contra ha
      exact hDis (propext ⟨fun h => (ha h).elim,fun hb => (hNo hb).elim⟩)
    rw [if_pos hYes,← hYes.1.2,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (hYes.1.2.trans_le (thresholdPolicy.stoppingTime_antitone_candidateValue θ r D x u i hba)))]

end ProphetSecretary.Model
