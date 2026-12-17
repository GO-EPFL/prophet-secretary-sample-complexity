import ProphetSecretary.FixedHorizon.RuntimeFamily
import ProphetSecretary.FixedHorizon.ValidationLearner
import ProphetSecretary.Statistics.Implementation.DiscreteOnlineExecution
import ProphetSecretary.Statistics.Implementation.RealFairDiscreteRuntime

/-! # Counting the numerical decisions and validation trajectories

For training we compute the minimum accepted time over all identities.
This also works on arrays with tied clocks. An online call only uses
the current observation and its observed past.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}

abbrev Query (n m : ℕ) (S : Type) :=
  Reservoir n m → Finset (Fin n) → ℝ → ℝ → S → ℝ × ℕ

def values (query : Query n m S) : ContinuationEstimator n m S :=
  fun q A u z r => (query q A u z r).1

def decision (lo d s width mix : ℝ) (query : Query n m S)
    (a : Reservoir n m) (j : Fin (J+1)) (r : RunSeed n J S)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) : Bool × ℕ :=
  let b := offset d s width mix (coins r) t H
  let out := countedArithmeticDiscreteDecision (lo+b) (1/4+b) query ⟨a,j,0⟩ t x H i r.1.1
  (out.1,out.2 + 12*n + 16*(J+1) + 32)

def decisionWork (n m J W : ℕ) :=
  n*(m+4)+10+(J+1)*(W+2) + 12*n + 16*(J+1) + 32

lemma decision_value (lo d s width mix : ℝ) (query : Query n m S)
    (q : Reservoir n m) (j : Fin (J+1)) (r : RunSeed n J S)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (decision lo d s width mix query (calibratedReservoir q) j r t i x H).1 =
      (family lo d s width mix (values query) j).decide (q,r) t i x H := by
  let b := offset d s width mix (coins r) t H
  exact countedArithmeticDiscreteDecision_value (lo+b) (1/4+b) query q j
    ⟨calibratedReservoir q,j,0⟩ rfl rfl t x H i r.1.1

lemma decision_work (lo d s width mix : ℝ) (query : Query n m S)
    (a : Reservoir n m) (j : Fin (J+1)) (r : RunSeed n J S)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) {W : ℕ}
    (hw : ∀ A u z e, (query a A u z e).2 ≤ W) :
    (decision lo d s width mix query a j r t i x H).2 ≤ decisionWork n m J W := by
  let b := offset d s width mix (coins r) t H
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (countedArithmeticDiscreteDecision_work (lo+b) (1/4+b) query ⟨a,j,0⟩ t x H i r.1.1 W hw) _) _) _

def validationEntry (lo d s width mix : ℝ) (query : Query n m S)
    (a : Reservoir n m) (j : Fin (J+1)) (ω : World n (RunSeed n J S)) (i : Fin n) : ℝ × ℕ :=
  let u := fun k => unitRamp (ω.2.1 k)
  let out := decision lo d s width mix query a j ω.2.2 (u i) i (ω.1 i)
    (history Finset.univ ω.1 u (u i))
  (if out.1 then u i else 1, out.2+10*n+5)

def validationTime (lo d s width mix : ℝ) (query : Query n m S)
    (a : Reservoir n m) (j : Fin (J+1)) (ω : World n (RunSeed n J S)) : ℝ × ℕ :=
  countedDiscreteMinimum 1 (List.ofFn (validationEntry lo d s width mix query a j ω))

def validationTimeWork (n m J W : ℕ) := 1+n*(decisionWork n m J W+10*n+5+3)

lemma validationTime_work (lo d s width mix : ℝ) (query : Query n m S)
    (a : Reservoir n m) (j : Fin (J+1)) (ω : World n (RunSeed n J S)) {W : ℕ}
    (hw : ∀ A u z e, (query a A u z e).2 ≤ W) :
    (validationTime lo d s width mix query a j ω).2 ≤ validationTimeWork n m J W := by
  unfold validationTime validationTimeWork
  have h := countedDiscreteMinimum_work (1:ℝ)
    (List.ofFn (validationEntry lo d s width mix query a j ω)) (decisionWork n m J W+10*n+5) (by
      intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact Nat.add_le_add_right (Nat.add_le_add_right
        (decision_work lo d s width mix query a j ω.2.2 _ i _ _ hw) _) _)
  simpa only [List.length_ofFn] using h

private lemma min_scan (l : List ℝ) (a b : ℝ) :
    a ≤ l.foldl min b ↔ a ≤ b ∧ ∀ x ∈ l, a ≤ x := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,ih,le_min_iff,List.mem_cons]
    aesop

lemma validationTime_value (lo d s width mix : ℝ) (query : Query n m S)
    (q : Reservoir n m) (j : Fin (J+1)) (ω : World n (RunSeed n J S)) :
    (validationTime lo d s width mix query (calibratedReservoir q) j ω).1 =
      Validation.times (family lo d s width mix (values query)) q ω j := by
  apply eq_of_forall_le_iff
  intro b
  rw [validationTime,countedDiscreteMinimum_value,List.map_ofFn,min_scan,
    Validation.times,Policy.le_stoppingTime_iff]
  simp only [List.mem_ofFn,Function.comp_def,forall_exists_index,forall_apply_eq_imp_iff,
    Policy.mem_accepted,Finset.mem_univ,true_and,Policy.action,validationEntry,decision_value]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,fun i hi => ?_⟩
    simpa only [hi,if_true] using h' i
  · rintro ⟨h,h'⟩
    refine ⟨h,fun i => ?_⟩
    split
    · exact h' i (by assumption)
    · exact h

end

end ProphetSecretary.FixedHorizon.Runtime
