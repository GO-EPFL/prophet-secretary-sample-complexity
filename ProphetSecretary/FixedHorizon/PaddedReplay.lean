import ProphetSecretary.Model.RankPolicy
import ProphetSecretary.Probability.CountedArrivalOrder
import ProphetSecretary.Model.TrainingZeroSimulation

/-! # Removing dummy observations in a counted rank callback

A scan in clock order tests the acceptance decisions at the dummy
identities before the current arrival. Each call reconstructs the
strict prefix at its own clock. The scan uses the same policy seed
throughout, even for repeated evaluations on different prefixes.
-/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Padded
open ProphetSecretary.Model ProphetSecretary.Probability
open ProphetSecretary.Model.ZeroSimulation

noncomputable section
variable {n N m k : ℕ}

abbrev Callback (n : ℕ) := ℝ → Fin n → ℝ → History n → Bool × ℕ

structure Result where
  answer : Bool
  work : ℕ
  calls : ℕ

def historyWork (l : ℕ) := 10*(l+1)+6

def replay (f : Callback (n+N)) (H : History n) (z : Fin N → ℝ) (t : ℝ) :
    List (Fin N) → Result
  | [] => ⟨true,1,0⟩
  | j :: js =>
    if z j < t then
      let a := f (z j) (Fin.natAdd n j) 0 (augmentedHistory H z (z j))
      let b := replay f H z t js
      ⟨(!a.1) && b.answer,a.2+historyWork (n+N)+b.work+4,b.calls+1⟩
    else
      let b := replay f H z t js
      ⟨b.answer,b.work+4,b.calls⟩

lemma replay_value (f : Callback (n+N)) (H : History n) (z : Fin N → ℝ)
    (t : ℝ) (js : List (Fin N)) :
    (replay f H z t js).answer = true ↔ ¬∃ j ∈ js, z j < t ∧
      (f (z j) (Fin.natAdd n j) 0 (augmentedHistory H z (z j))).1 = true := by
  induction js with
  | nil => simp [replay]
  | cons j js ih =>
    by_cases ht : z j < t
    · simp only [replay,if_pos ht,Bool.and_eq_true,Bool.not_eq_true',ih,List.mem_cons]
      constructor
      · rintro ⟨hx,hs⟩ ⟨i,hi,ht',ha⟩
        rcases hi with rfl|hi
        · simp [hx] at ha
        · exact hs ⟨i,hi,ht',ha⟩
      · intro h
        constructor
        · exact Bool.eq_false_iff.mpr fun ha => h ⟨j,Or.inl rfl,ht,ha⟩
        · rintro ⟨i,hi,ht',ha⟩
          exact h ⟨i,Or.inr hi,ht',ha⟩
    · simp only [replay,if_neg ht,ih,List.mem_cons]
      constructor
      · rintro h ⟨i,hi,ht',ha⟩
        rcases hi with rfl|hi
        · exact ht ht'
        · exact h ⟨i,hi,ht',ha⟩
      · rintro h ⟨i,hi,ht',ha⟩
        exact h ⟨i,Or.inr hi,ht',ha⟩

lemma replay_bound (f : Callback (n+N)) {B : ℕ} (hf : ∀ t i x H,(f t i x H).2 ≤ B)
    (H : History n) (z : Fin N → ℝ) (t : ℝ) (js : List (Fin N)) :
    (replay f H z t js).work ≤ js.length*(B+historyWork (n+N)+4)+1 ∧
      (replay f H z t js).calls ≤ js.length := by
  induction js with
  | nil => simp [replay]
  | cons j js ih =>
    have h := hf (z j) (Fin.natAdd n j) 0 (augmentedHistory H z (z j))
    rw [replay,List.length_cons, Nat.add_mul,one_mul]
    split <;> dsimp only <;> omega

def dummyOrder (z : Fin N → ℝ) : List (Fin N) :=
  List.ofFn (countedArrivalOrder z).1

lemma dummyOrder_all (z : Fin N → ℝ) (j : Fin N) : j ∈ dummyOrder z := by
  rw [dummyOrder,List.mem_ofFn]
  exact (countedArrivalOrder z).1.surjective j

lemma dummyOrder_ordered (z : Fin N → ℝ) :
    Monotone (fun i => z ((countedArrivalOrder z).1 i)) := countedArrivalOrder_monotone z

def decision (f : Callback (n+N)) (v : Fin n → ℝ) (z : Fin N → ℝ)
    (r i : Fin n) (x : ℝ) (H : RankHistory n) : Result :=
  let h := fun j => (H j).map (fun a => (v a.1,a.2))
  let t := v r
  let b := replay f h z t (dummyOrder z)
  let a := f t (Fin.castAdd N i) x (augmentedHistory h z t)
  ⟨a.1 && b.answer,b.work+a.2+historyWork (n+N)+6*n+8+(countedArrivalOrder z).2+3*N+2,b.calls+1⟩

def callbackCost (n N B : ℕ) :=
  N*(B+historyWork (n+N)+4)+1+B+historyWork (n+N)+6*n+8+10*(N+1)^2+3*N+2

theorem decision_bound (f : Callback (n+N)) {B : ℕ} (hf : ∀ t i x H,(f t i x H).2 ≤ B)
    (v : Fin n → ℝ) (z : Fin N → ℝ) (r i : Fin n) (x : ℝ) (H : RankHistory n) :
    (decision f v z r i x H).work ≤ callbackCost n N B ∧
      (decision f v z r i x H).calls ≤ N+1 := by
  let h := fun j => (H j).map (fun a => (v a.1,a.2))
  have hr := replay_bound f hf h z (v r) (dummyOrder z)
  rw [show (dummyOrder z).length = N by simp [dummyOrder]] at hr
  have ha := hf (v r) (Fin.castAdd N i) x (augmentedHistory h z (v r))
  have h := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add hr.1 ha) (historyWork (n+N))) (6*n)) 8
  exact ⟨Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add h (countedArrivalOrder_work z)) _) _,Nat.succ_le_succ hr.2⟩

end

end ProphetSecretary.FixedHorizon.Padded
