import ProphetSecretary.Analysis.SixSampleExecution

/-! # Hard six-sample work bounds on invariant state classes -/

open scoped BigOperators

namespace ProphetSecretary.Analysis

variable {State Seed Transition Value : Type*} [Field Value]

private lemma sixVectorGet {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i=f i := by simp [Vector.get]

theorem countedSixSampleEstimate_work_valid (D : MultilevelRecursion State Seed Transition Value)
    (frameWork : State → ℕ) (sampleWork : State → Seed → ℕ)
    (payoffWork : State → Transition → Value → ℕ) (Valid : State → Prop) (W : ℕ)
    (hf : ∀ x,Valid x → frameWork x≤W) (hs : ∀ x,Valid x → ∀ s,sampleWork x s≤W)
    (hChild : ∀ x,Valid x → ∀ s,Valid (D.child x (D.sample x s)))
    (hp : ∀ x,Valid x → ∀ s v,payoffWork x (D.sample x s) v≤W)
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) (hx : Valid x) :
    (countedSixSampleEstimate D frameWork sampleWork payoffWork r x t).2≤
      100*(W+1)*sixSampleTreeWork r t := by
  induction t generalizing x with
  | zero =>
    simp only [countedSixSampleEstimate,sixSampleTreeWork,mul_one]
    have := hf x hx
    omega
  | one transition =>
    simp only [countedSixSampleEstimate]
    split_ifs with he
    · have := hf x hx
      simp only [sixSampleTreeWork]
      omega
    · simp only [sixVectorGet]
      have hq (j : Fin 6) : sampleWork x (transition j)+(frameWork (D.child x (D.sample x (transition j)))+2)+
          payoffWork x (D.sample x (transition j))
            (if D.isEmpty (D.child x (D.sample x (transition j))) then D.emptyValue (D.child x (D.sample x (transition j)))
              else D.offset (D.child x (D.sample x (transition j))))+8≤3*W+10 := by
        have := hs x hx (transition j)
        have := hf (D.child x (D.sample x (transition j))) (hChild x hx (transition j))
        have := hp x hx (transition j)
          (if D.isEmpty (D.child x (D.sample x (transition j))) then D.emptyValue (D.child x (D.sample x (transition j)))
            else D.offset (D.child x (D.sample x (transition j))))
        omega
      have hsum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hq j)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
      have := hf x hx
      simp only [sixSampleTreeWork]
      omega
  | @step r previous transition upper lower hPrev hUpper hLower =>
    simp only [countedSixSampleEstimate]
    split_ifs with he
    · have hT : 1≤sixSampleTreeWork (r+2) (.step previous transition upper lower) := by
        simp only [sixSampleTreeWork]
        omega
      have h := Nat.mul_le_mul_left (100*(W+1)) hT
      have := hf x hx
      omega
    · simp only [sixVectorGet]
      have hP := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hPrev j x hx)
      have hQ (j : Fin 6) :
          sampleWork x (transition j)+
            (countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) (D.child x (D.sample x (transition j))) (upper j)).2+
            (countedSixSampleEstimate D frameWork sampleWork payoffWork r (D.child x (D.sample x (transition j))) (lower j)).2+
            payoffWork x (D.sample x (transition j))
              (countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) (D.child x (D.sample x (transition j))) (upper j)).1+
            payoffWork x (D.sample x (transition j))
              (countedSixSampleEstimate D frameWork sampleWork payoffWork r (D.child x (D.sample x (transition j))) (lower j)).1+8≤
          100*(W+1)*(sixSampleTreeWork (r+1) (upper j)+sixSampleTreeWork r (lower j))+3*W+8 := by
        have := hUpper j (D.child x (D.sample x (transition j))) (hChild x hx (transition j))
        have := hLower j (D.child x (D.sample x (transition j))) (hChild x hx (transition j))
        have := hs x hx (transition j)
        have := hp x hx (transition j)
          (countedSixSampleEstimate D frameWork sampleWork payoffWork (r+1) (D.child x (D.sample x (transition j))) (upper j)).1
        have := hp x hx (transition j)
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
      have := hf x hx
      omega

end ProphetSecretary.Analysis
