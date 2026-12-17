import ProphetSecretary.Analysis.MultilevelEstimator

/-!
# The six-sample multilevel estimator

Each recursive correction has an independent transition and two independent
child trees. Six additional trees evaluate the preceding level at the same
state. Intermediate estimates are not clipped.
-/

open scoped BigOperators

namespace ProphetSecretary.Analysis

inductive SixSampleTree (Seed : Type*) : ℕ → Type _
  | zero : SixSampleTree Seed 0
  | one (transition : Fin 6 → Seed) : SixSampleTree Seed 1
  | step {r : ℕ}
      (previous : Fin 6 → SixSampleTree Seed (r+1))
      (transition : Fin 6 → Seed)
      (upper : Fin 6 → SixSampleTree Seed (r+1))
      (lower : Fin 6 → SixSampleTree Seed r) : SixSampleTree Seed (r+2)

variable {State Seed Transition Value : Type*}

/-- The waiting payoff is the level-zero approximation. Empty states are
exact at every level. The coefficient of a transition average is one quarter. -/
def sixSampleEstimate [Field Value]
    (D : MultilevelRecursion State Seed Transition Value) :
    (r : ℕ) → State → SixSampleTree Seed r → Value
  | 0, x, .zero => if D.isEmpty x then D.emptyValue x else D.offset x
  | 1, x, .one transition =>
      if D.isEmpty x then D.emptyValue x else
        D.offset x + (1/24)*∑ j : Fin 6,
          let y := D.sample x (transition j)
          D.payoff x y (if D.isEmpty (D.child x y) then D.emptyValue (D.child x y)
            else D.offset (D.child x y))
  | r+2, x, .step previous transition upper lower =>
      if D.isEmpty x then D.emptyValue x else
        (1/6)*∑ j : Fin 6, sixSampleEstimate D (r+1) x (previous j) +
        (1/24)*∑ j : Fin 6,
          let y := D.sample x (transition j)
          let child := D.child x y
          D.payoff x y (sixSampleEstimate D (r+1) child (upper j)) -
            D.payoff x y (sixSampleEstimate D r child (lower j))

@[simp] lemma sixSampleEstimate_empty [Field Value]
    (D : MultilevelRecursion State Seed Transition Value) (r : ℕ) (x : State)
    (hx : D.isEmpty x=true) (t : SixSampleTree Seed r) :
    sixSampleEstimate D r x t=D.emptyValue x := by
  cases t <;> simp only [sixSampleEstimate,hx,ite_true]

/-- A full node count charges the root, transitions, and every recursive
call, including calls omitted on null or empty branches. -/
def sixSampleTreeWork : (r : ℕ) → SixSampleTree Seed r → ℕ
  | 0, .zero => 1
  | 1, .one _ => 13
  | r+2, .step previous _ upper lower =>
      7 + (∑ j : Fin 6, sixSampleTreeWork (r+1) (previous j)) +
        (∑ j : Fin 6, sixSampleTreeWork (r+1) (upper j)) +
        (∑ j : Fin 6, sixSampleTreeWork r (lower j))

/-- The hard tree-size bound in `thm:scalar-planner`. -/
theorem sixSampleTreeWork_le (r : ℕ) (t : SixSampleTree Seed r) :
    sixSampleTreeWork r t≤13^r := by
  induction t with
  | zero => simp [sixSampleTreeWork]
  | one transition => simp [sixSampleTreeWork]
  | @step r previous transition upper lower hPrev hUpper hLower =>
    have hp := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hPrev j)
    have hu := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hUpper j)
    have hl := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hLower j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hp hu hl
    have hq : 1≤(13:ℕ)^r := Nat.one_le_pow _ _ (by decide)
    simp only [sixSampleTreeWork,pow_succ] at hp hu hl ⊢
    omega

/-- Absolute intermediate values grow at most linearly with the level. -/
theorem sixSampleEstimate_abs_le [Field Value] [LinearOrder Value] [IsStrictOrderedRing Value]
    (D : MultilevelRecursion State Seed Transition Value)
    (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4)
    (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) :
    |sixSampleEstimate D r x t|≤4+(r:Value)/4 := by
  induction t generalizing x with
  | zero =>
    simp only [sixSampleEstimate,Nat.cast_zero,zero_div,add_zero]
    split_ifs with hx
    · exact hEmpty x hx
    · exact hOffset x
  | one transition =>
    simp only [sixSampleEstimate,Nat.cast_one]
    split_ifs with hx
    · exact (hEmpty x hx).trans (by norm_num)
    · have hs : |∑ j : Fin 6, let y := D.sample x (transition j)
          D.payoff x y (if D.isEmpty (D.child x y) then D.emptyValue (D.child x y)
            else D.offset (D.child x y))|≤6 := by
        calc
          _ ≤ ∑ j : Fin 6, |let y := D.sample x (transition j)
              D.payoff x y (if D.isEmpty (D.child x y) then D.emptyValue (D.child x y)
                else D.offset (D.child x y))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 6, (1:Value) := by
            apply Finset.sum_le_sum
            intro j _
            dsimp only
            have h := hPay x (D.sample x (transition j))
              (if D.isEmpty (D.child x (D.sample x (transition j))) then
                D.emptyValue (D.child x (D.sample x (transition j)))
                else D.offset (D.child x (D.sample x (transition j))))
            exact abs_le.mpr ⟨by linarith only [h.1], h.2⟩
          _ = _ := by norm_num
      have ht := abs_add_le (D.offset x) ((1/24:Value)*∑ j : Fin 6,
          let y := D.sample x (transition j)
          D.payoff x y (if D.isEmpty (D.child x y) then D.emptyValue (D.child x y)
            else D.offset (D.child x y)))
      rw [abs_mul,abs_of_pos (by norm_num : (0:Value)<1/24)] at ht
      linarith [hOffset x]
  | @step r previous transition upper lower hPrev _hUpper _hLower =>
    simp only [sixSampleEstimate]
    split_ifs with hx
    · exact (hEmpty x hx).trans (le_add_of_nonneg_right (by positivity))
    · have hP : |∑ j : Fin 6, sixSampleEstimate D (r+1) x (previous j)|≤
          6*(4+((r+1:ℕ):Value)/4) := by
        calc
          _ ≤ ∑ j : Fin 6, |sixSampleEstimate D (r+1) x (previous j)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 6, (4+((r+1:ℕ):Value)/4) :=
            Finset.sum_le_sum (fun j _ => hPrev j x)
          _ = _ := by simp
      have hC : |∑ j : Fin 6, let y := D.sample x (transition j)
          let child := D.child x y
          D.payoff x y (sixSampleEstimate D (r+1) child (upper j)) -
            D.payoff x y (sixSampleEstimate D r child (lower j))|≤6 := by
        calc
          _ ≤ ∑ j : Fin 6, |let y := D.sample x (transition j)
              let child := D.child x y
              D.payoff x y (sixSampleEstimate D (r+1) child (upper j)) -
                D.payoff x y (sixSampleEstimate D r child (lower j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 6, (1:Value) := by
            apply Finset.sum_le_sum
            intro j _
            dsimp only
            have hu := hPay x (D.sample x (transition j))
              (sixSampleEstimate D (r+1) (D.child x (D.sample x (transition j))) (upper j))
            have hl := hPay x (D.sample x (transition j))
              (sixSampleEstimate D r (D.child x (D.sample x (transition j))) (lower j))
            exact abs_le.mpr ⟨by linarith only [hu.1,hl.2],by linarith only [hu.2,hl.1]⟩
          _ = _ := by norm_num
      have ht := abs_add_le
        ((1/6:Value)*∑ j : Fin 6, sixSampleEstimate D (r+1) x (previous j))
        ((1/24:Value)*∑ j : Fin 6, let y := D.sample x (transition j)
          let child := D.child x y
          D.payoff x y (sixSampleEstimate D (r+1) child (upper j)) -
            D.payoff x y (sixSampleEstimate D r child (lower j)))
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:Value)<1/6),
        abs_of_pos (by norm_num : (0:Value)<1/24)] at ht
      push_cast
      push_cast at hP
      linarith

end ProphetSecretary.Analysis
