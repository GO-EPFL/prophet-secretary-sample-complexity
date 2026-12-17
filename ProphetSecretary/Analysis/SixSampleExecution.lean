import ProphetSecretary.Analysis.SixSampleEstimator

/-!
# Counted arithmetic execution of a six-sample tree

The callback counters charge state preparation, transition generation and
payoff evaluation. The remaining counters charge arithmetic, array access
and traversal in this evaluator.
-/

open scoped BigOperators

namespace ProphetSecretary.Analysis

variable {State Seed Transition Value : Type*} [Field Value]

def countedSixSampleEstimate (D : MultilevelRecursion State Seed Transition Value)
    (frameWork : State → ℕ) (sampleWork : State → Seed → ℕ)
    (payoffWork : State → Transition → Value → ℕ) :
    (r : ℕ) → State → SixSampleTree Seed r → Value × ℕ
  | 0, x, .zero => (if D.isEmpty x then D.emptyValue x else D.offset x,frameWork x+2)
  | 1, x, .one transition =>
    if D.isEmpty x then (D.emptyValue x,frameWork x+2) else
      let q := Vector.ofFn fun j : Fin 6 =>
        let y := D.sample x (transition j)
        let e := countedSixSampleEstimate D frameWork sampleWork payoffWork 0 (D.child x y) .zero
        (D.payoff x y e.1,sampleWork x (transition j)+e.2+payoffWork x y e.1+8)
      (D.offset x+(1/24)*(∑ j : Fin 6,(q.get j).1),frameWork x+(∑ j : Fin 6,(q.get j).2)+20)
  | r+2, x, .step previous transition upper lower =>
    if D.isEmpty x then (D.emptyValue x,frameWork x+2) else
      let p := Vector.ofFn fun j : Fin 6 =>
        countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) x (previous j)
      let q := Vector.ofFn fun j : Fin 6 =>
        let y := D.sample x (transition j)
        let child := D.child x y
        let u := countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) child (upper j)
        let l := countedSixSampleEstimate D frameWork sampleWork payoffWork r child (lower j)
        (D.payoff x y u.1-D.payoff x y l.1,
          sampleWork x (transition j)+u.2+l.2+payoffWork x y u.1+payoffWork x y l.1+8)
      ((1/6)*(∑ j : Fin 6,(p.get j).1)+(1/24)*(∑ j : Fin 6,(q.get j).1),
        frameWork x+(∑ j : Fin 6,(p.get j).2)+(∑ j : Fin 6,(q.get j).2)+40)

private lemma sixVectorGet {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i=f i := by simp [Vector.get]

theorem countedSixSampleEstimate_value (D : MultilevelRecursion State Seed Transition Value)
    (frameWork : State → ℕ) (sampleWork : State → Seed → ℕ)
    (payoffWork : State → Transition → Value → ℕ)
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) :
    (countedSixSampleEstimate D frameWork sampleWork payoffWork r x t).1=sixSampleEstimate D r x t := by
  induction t generalizing x with
  | zero => rfl
  | one transition =>
    simp only [countedSixSampleEstimate,sixSampleEstimate]
    split_ifs <;> simp only [sixVectorGet]
  | @step r previous transition upper lower hp hu hl =>
    simp only [countedSixSampleEstimate,sixSampleEstimate]
    split_ifs
    · rfl
    · simp only [sixVectorGet,hp,hu,hl]

theorem countedSixSampleEstimate_work (D : MultilevelRecursion State Seed Transition Value)
    (frameWork : State → ℕ) (sampleWork : State → Seed → ℕ)
    (payoffWork : State → Transition → Value → ℕ) (W : ℕ)
    (hf : ∀ x, frameWork x≤W) (hs : ∀ x s, sampleWork x s≤W)
    (hp : ∀ x y v, payoffWork x y v≤W)
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) :
    (countedSixSampleEstimate D frameWork sampleWork payoffWork r x t).2≤
      100*(W+1)*sixSampleTreeWork r t := by
  induction t generalizing x with
  | zero =>
    simp only [countedSixSampleEstimate,sixSampleTreeWork,mul_one]
    have := hf x
    omega
  | one transition =>
    simp only [countedSixSampleEstimate]
    split_ifs with hx
    · have := hf x
      simp only [sixSampleTreeWork]
      omega
    · simp only [sixVectorGet]
      have hq (j : Fin 6) : sampleWork x (transition j)+(frameWork (D.child x (D.sample x (transition j)))+2)+
          payoffWork x (D.sample x (transition j))
            (if D.isEmpty (D.child x (D.sample x (transition j))) then D.emptyValue (D.child x (D.sample x (transition j)))
              else D.offset (D.child x (D.sample x (transition j))))+8≤3*W+10 := by
        have := hs x (transition j)
        have := hf (D.child x (D.sample x (transition j)))
        have := hp x (D.sample x (transition j))
          (if D.isEmpty (D.child x (D.sample x (transition j))) then D.emptyValue (D.child x (D.sample x (transition j)))
            else D.offset (D.child x (D.sample x (transition j))))
        omega
      have hsum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hq j)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
      have := hf x
      simp only [sixSampleTreeWork]
      omega
  | @step r previous transition upper lower hPrev hUpper hLower =>
    simp only [countedSixSampleEstimate]
    split_ifs with hx
    · have hT : 1≤sixSampleTreeWork (r+2) (.step previous transition upper lower) := by
        simp only [sixSampleTreeWork]
        omega
      have h := Nat.mul_le_mul_left (100*(W+1)) hT
      have := hf x
      omega
    · simp only [sixVectorGet]
      have hP := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hPrev j x)
      have hQ (j : Fin 6) :
          sampleWork x (transition j)+
            (countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) (D.child x (D.sample x (transition j))) (upper j)).2+
            (countedSixSampleEstimate D frameWork sampleWork payoffWork r (D.child x (D.sample x (transition j))) (lower j)).2+
            payoffWork x (D.sample x (transition j))
              (countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) (D.child x (D.sample x (transition j))) (upper j)).1+
            payoffWork x (D.sample x (transition j))
              (countedSixSampleEstimate D frameWork sampleWork payoffWork r (D.child x (D.sample x (transition j))) (lower j)).1+8≤
          100*(W+1)*(sixSampleTreeWork (r+1) (upper j)+sixSampleTreeWork r (lower j))+3*W+8 := by
        have := hUpper j (D.child x (D.sample x (transition j)))
        have := hLower j (D.child x (D.sample x (transition j)))
        have := hs x (transition j)
        have := hp x (D.sample x (transition j))
          (countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) (D.child x (D.sample x (transition j))) (upper j)).1
        have := hp x (D.sample x (transition j))
          (countedSixSampleEstimate D frameWork sampleWork payoffWork r (D.child x (D.sample x (transition j))) (lower j)).1
        rw [Nat.mul_add]
        omega
      have hQQ := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hQ j)
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.mul_sum] at hP hQQ
      change _≤100*(W+1)*(7+(∑ j : Fin 6, sixSampleTreeWork (r+1) (previous j))+
        (∑ j : Fin 6, sixSampleTreeWork (r+1) (upper j))+(∑ j : Fin 6, sixSampleTreeWork r (lower j)))
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ⊢
      rw [Nat.mul_add] at hQQ
      have := hf x
      omega

end ProphetSecretary.Analysis
