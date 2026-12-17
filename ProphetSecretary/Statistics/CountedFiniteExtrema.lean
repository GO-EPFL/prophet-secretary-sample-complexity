import ProphetSecretary.Statistics.OuterCutoffLaw
import ProphetSecretary.Probability.CountedOrderStatistic
import ProphetSecretary.Probability.OrderStatisticBounds

/-! # Counted extrema of finite arrays -/
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n : ℕ}

def countedMaximumFrom {α : Type*} [LinearOrder α] : α → List α → α × ℕ
  | a, [] => (a,1)
  | a, b :: l => let q := countedMaximumFrom (max a b) l; (q.1,q.2+2)

lemma countedMaximumFrom_le_iff {α : Type*} [LinearOrder α] (a c : α) (l : List α) :
    (countedMaximumFrom a l).1 ≤ c ↔ a ≤ c ∧ ∀ b ∈ l, b ≤ c := by
  induction l generalizing a with
  | nil => simp [countedMaximumFrom]
  | cons b l ih =>
    simp only [countedMaximumFrom, ih, max_le_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hb⟩,hl⟩
      exact ⟨ha,fun d h => h.elim (fun e => e.symm ▸ hb) (hl d)⟩
    · rintro ⟨ha,hl⟩
      exact ⟨⟨ha,hl b (Or.inl rfl)⟩,fun d h => hl d (Or.inr h)⟩

lemma countedMaximumFrom_work {α : Type*} [LinearOrder α] (a : α) (l : List α) :
    (countedMaximumFrom a l).2 = 2*l.length+1 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [countedMaximumFrom, ih, List.length_cons]; omega

def countedFiniteMaximum {α : Type*} [LinearOrder α] (hn : 0<n) (f : Fin n → α) : α × ℕ :=
  let q := countedMaximumFrom (f ⟨0,hn⟩) (List.ofFn f)
  (q.1,q.2+n+1)

def countedFiniteMinimum {α : Type*} [LinearOrder α] (hn : 0<n) (f : Fin n → α) : α × ℕ :=
  countedFiniteMaximum (α := αᵒᵈ) hn f

lemma countedFiniteMaximum_value {α : Type*} [LinearOrder α] (hn : 0<n) (f : Fin n → α) :
    (countedFiniteMaximum hn f).1 = Finset.univ.sup' (outerOfferIndices_nonempty hn) f := by
  apply eq_of_forall_ge_iff
  intro c
  change (countedMaximumFrom (f ⟨0,hn⟩) (List.ofFn f)).1 ≤ c ↔ _
  rw [countedMaximumFrom_le_iff, Finset.sup'_le_iff]
  constructor
  · intro h i _
    exact h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h
    refine ⟨h _ (Finset.mem_univ _), ?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i (Finset.mem_univ _)

lemma countedFiniteMinimum_value {α : Type*} [LinearOrder α] (hn : 0<n) (f : Fin n → α) :
    (countedFiniteMinimum hn f).1 = Finset.univ.inf' (outerOfferIndices_nonempty hn) f :=
  countedFiniteMaximum_value (α := αᵒᵈ) hn f

lemma countedFiniteMaximum_work {α : Type*} [LinearOrder α] (hn : 0<n) (f : Fin n → α) :
    (countedFiniteMaximum hn f).2 = 3*n+2 := by
  simp only [countedFiniteMaximum, countedMaximumFrom_work, List.length_ofFn]
  omega

lemma countedFiniteMaximum_map {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Monotone f) (hn : 0<n) (x : Fin n → A) :
    (countedFiniteMaximum hn (f ∘ x)).1=f (countedFiniteMaximum hn x).1 := by
  rw [countedFiniteMaximum_value,countedFiniteMaximum_value]
  exact (Finset.apply_sup'_eq_sup'_comp _ f (fun a b => hf.map_sup a b)).symm

lemma countedFiniteMinimum_map {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Monotone f) (hn : 0<n) (x : Fin n → A) :
    (countedFiniteMinimum hn (f ∘ x)).1=f (countedFiniteMinimum hn x).1 := by
  rw [countedFiniteMinimum_value,countedFiniteMinimum_value]
  exact (Finset.apply_inf'_eq_inf'_comp _ f (fun a b => hf.map_inf a b)).symm

lemma countedFiniteMaximum_attained {A : Type*} [LinearOrder A] (hn : 0<n) (x : Fin n → A) :
    ∃ i,(countedFiniteMaximum hn x).1=x i := by
  rw [countedFiniteMaximum_value]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (outerOfferIndices_nonempty hn) x
  exact ⟨i,hi⟩

lemma countedFiniteMinimum_attained {A : Type*} [LinearOrder A] (hn : 0<n) (x : Fin n → A) :
    ∃ i,(countedFiniteMinimum hn x).1=x i :=
  countedFiniteMaximum_attained (A:=Aᵒᵈ) hn x

lemma countedOrderStatistic_map {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Monotone f) (k : Fin n) (x : Fin n → A) :
    (countedOrderStatistic k (f ∘ x)).1=f (countedOrderStatistic k x).1 := by
  rw [countedOrderStatistic_value,countedOrderStatistic_value]
  exact (ProphetSecretary.Probability.sampleOrderStatistic_map _ _ _ x f hf).symm

end ProphetSecretary.Statistics.Calibration
