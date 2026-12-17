import ProphetSecretary.Statistics.CanonicalSixSampleTree

/-! # Hard binary work of the six-sample arithmetic tree -/

open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

def canonicalSixBitUnit (B V P : ℕ) : ℕ :=
  let A := 2*B+V+5
  let H := 50*(B+V+10)
  100*(P+binaryArrayCharge 13 A+3600*(H+2)^3+10)

namespace CountedPlannerRecursion

variable {State Context Seed Transition : Type*}

set_option maxHeartbeats 800000 in
theorem canonicalSixEstimate_work (D : CountedPlannerRecursion State Context Seed Transition BinaryRational)
    (G : ℕ → State → Prop) (R B V P : ℕ)
    (hPrepare : ∀ r x,r≤R → G r x →
      (D.prepare x).2≤P ∧ RationalHeight (D.prepare x).1.offset.value B)
    (hSample : ∀ r x s,r≤R → G r x → (D.sample (D.prepare x).1.context s).2≤P)
    (hChild : ∀ r x s j,r≤R → G r x → j<r →
      let q := (D.prepare x).1.context
      let c := D.child q (D.sample q s).1
      c.2≤P ∧ G j c.1)
    (hPayoff : ∀ r x s a,r≤R → G r x → RationalHeight a.value V →
      let q := (D.prepare x).1.context
      let pay := D.payoff q (D.sample q s).1 a
      pay.2≤P ∧ RationalHeight pay.1.value B)
    (hValue : ∀ r x t,r≤R → G r x → RationalHeight (D.sixEstimate r x t).1.value V)
    (hLower : ∀ r j x,j≤r → G r x → G j x)
    (r : ℕ) (hr : r≤R) (x : State) (hx : G r x) (t : SixSampleTree Seed r) :
    (D.canonicalSixEstimate r x t).2≤canonicalSixBitUnit B V P*sixSampleTreeWork r t := by
  let A := 2*B+V+5
  let H := 50*(B+V+10)
  let M := binaryArrayCharge 13 A
  let C := 3600*(H+2)^3
  let W := canonicalSixBitUnit B V P
  have hW : W=100*(P+M+C+10) := rfl
  have hBA : B≤A := by dsimp only [A]; omega
  have hVA : V≤A := by dsimp only [A]; omega
  have hBH : B≤H := by dsimp only [H]; omega
  have hAH : 6*(A+1)+5≤H := by dsimp only [A,H]; omega
  have h6 : RationalHeight (6:BinaryRational).value 5 := by
    rw [show (6:BinaryRational).value=(6:ℚ) from BinaryRational.ofRat_value 6]
    exact rationalHeight_natCast 6 5 (by decide)
  have h24 : RationalHeight (24:BinaryRational).value 5 := by
    rw [show (24:BinaryRational).value=(24:ℚ) from BinaryRational.ofRat_value 24]
    exact rationalHeight_natCast 24 5 (by decide)
  have hAvg (den : BinaryRational) (f : Fin 6 → BinaryRational × ℕ)
      (hd : RationalHeight den.value 5) (hf : ∀ j,RationalHeight (f j).1.value A) :
      (countedCanonicalSixAverage den f).2≤(∑ j : Fin 6,(f j).2)+M+C+55 ∧
      RationalHeight (countedCanonicalSixAverage den f).1.value H :=
    ⟨countedCanonicalSixAverage_work den f A H hd hf hAH,
      (countedCanonicalSixAverage_height den f A hd hf).mono hAH⟩
  have hCV (j : ℕ) (q : State) (v : SixSampleTree Seed j) (hj : j≤R) (hq : G j q) :
      RationalHeight (D.canonicalSixEstimate j q v).1.value V := by
    rw [canonicalSixEstimate_value]
    exact hValue j q v hj hq
  change (D.canonicalSixEstimate r x t).2≤W*sixSampleTreeWork r t
  induction t generalizing x with
  | zero =>
    have hp := (hPrepare 0 x hr hx).1
    simp only [canonicalSixEstimate,sixSampleTreeWork,mul_one]
    rw [hW]
    omega
  | one s =>
    let q := D.prepare x
    have hq := hPrepare 1 x hr hx
    by_cases he : q.1.empty=true
    · simp only [canonicalSixEstimate,show (D.prepare x).1.empty=true from he,if_true,sixSampleTreeWork]
      change q.2+2≤W*13
      dsimp only [q] at *
      rw [hW] at *
      omega
    · let f := fun j : Fin 6 =>
        let y := D.sample q.1.context (s j)
        let child := D.child q.1.context y.1
        let v := D.canonicalSixEstimate 0 child.1 .zero
        let pay := D.payoff q.1.context y.1 v.1
        (pay.1,y.2+child.2+v.2+pay.2+8)
      have hCh (j : Fin 6) := hChild 1 x (s j) 0 hr hx (by decide)
      have hPay (j : Fin 6) := hPayoff 1 x (s j) _ hr hx
        (hCV 0 _ .zero (by omega) (hCh j).2)
      have hF (j : Fin 6) : RationalHeight (f j).1.value A := (hPay j).2.mono hBA
      have hFW (j : Fin 6) : (f j).2≤4*P+10 := by
        have hs := hSample 1 x (s j) hr hx
        have hch := (hCh j).1
        have hpr := (hPrepare 0 _ (by omega) (hCh j).2).1
        have hpa := (hPay j).1
        change _+(D.canonicalSixEstimate 0 _ .zero).2+_+8≤_
        simp only [canonicalSixEstimate] at hpa ⊢
        dsimp only [q] at *
        omega
      have hSum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hFW j)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hSum
      have hA := hAvg 24 f h24 hF
      have hOp := BinaryRational.countedOperation_work .add q.1.offset (countedCanonicalSixAverage 24 f).1 H
        (hq.2.mono hBH) hA.2
      simp only [canonicalSixEstimate,show ¬(D.prepare x).1.empty=true from he,sixSampleTreeWork]
      change q.2+(countedCanonicalSixAverage 24 f).2+
        (BinaryRational.countedOperation .add q.1.offset (countedCanonicalSixAverage 24 f).1).2+3≤W*13
      dsimp only [q] at *
      rw [hW] at *
      omega
  | @step r previous s upper lower hP hU hL =>
    let q := D.prepare x
    have hq := hPrepare (r+2) x hr hx
    by_cases he : q.1.empty=true
    · have hPos : 1≤sixSampleTreeWork (r+2) (.step previous s upper lower) := by
        simp only [sixSampleTreeWork]; omega
      have hM := Nat.mul_le_mul_left W hPos
      simp only [canonicalSixEstimate,show (D.prepare x).1.empty=true from he,if_true]
      change q.2+2≤_
      dsimp only [q] at *
      rw [hW] at *
      omega
    · let a := fun j : Fin 6 => D.canonicalSixEstimate (r+1) x (previous j)
      let f := fun j : Fin 6 =>
        let y := D.sample q.1.context (s j)
        let child := D.child q.1.context y.1
        let plus := D.canonicalSixEstimate (r+1) child.1 (upper j)
        let minus := D.canonicalSixEstimate r child.1 (lower j)
        let ap := D.payoff q.1.context y.1 plus.1
        let am := D.payoff q.1.context y.1 minus.1
        let d := BinaryRational.countedOperation .sub ap.1 am.1
        (d.1,y.2+child.2+plus.2+minus.2+ap.2+am.2+d.2+6)
      have hPrevG : G (r+1) x := hLower (r+2) (r+1) x (by omega) hx
      have hChU (j : Fin 6) := hChild (r+2) x (s j) (r+1) hr hx (by omega)
      have hChL (j : Fin 6) := hChild (r+2) x (s j) r hr hx (by omega)
      have hPayU (j : Fin 6) := hPayoff (r+2) x (s j) _ hr hx
        (hCV (r+1) _ (upper j) (by omega) (hChU j).2)
      have hPayL (j : Fin 6) := hPayoff (r+2) x (s j) _ hr hx
        (hCV r _ (lower j) (by omega) (hChL j).2)
      have ha (j : Fin 6) : RationalHeight (a j).1.value A :=
        (hCV (r+1) x (previous j) (by omega) hPrevG).mono hVA
      have haW := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hP j (by omega) x hPrevG)
      have hDiff (j : Fin 6) : RationalHeight (f j).1.value A := by
        change RationalHeight (BinaryRational.countedOperation .sub _ _).1.value A
        rw [BinaryRational.countedOperation_value,BinaryRational.applyOperation]
        change RationalHeight (BinaryRational.valueHom (_-_)) A
        rw [map_sub]
        exact ((hPayU j).2.sub (hPayL j).2).mono (by dsimp only [A]; omega)
      have hFW (j : Fin 6) : (f j).2≤W*(sixSampleTreeWork (r+1) (upper j)+sixSampleTreeWork r (lower j))+4*P+C+6 := by
        have hs := hSample (r+2) x (s j) hr hx
        have hc := (hChU j).1
        have hu := hU j (by omega) _ (hChU j).2
        have hl := hL j (by omega) _ (hChL j).2
        have hp := (hPayU j).1
        have hm := (hPayL j).1
        have hd := BinaryRational.countedOperation_work .sub _ _ H ((hPayU j).2.mono hBH) ((hPayL j).2.mono hBH)
        dsimp only [f]
        rw [Nat.mul_add]
        dsimp only [q] at *
        omega
      have hfW := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hFW j)
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
        ←Finset.mul_sum,Nat.mul_add] at haW hfW
      have hAvgP := hAvg 6 a h6 ha
      have hAvgF := hAvg 24 f h24 hDiff
      have hOp := BinaryRational.countedOperation_work .add _ _ H hAvgP.2 hAvgF.2
      simp only [canonicalSixEstimate,show ¬(D.prepare x).1.empty=true from he]
      change q.2+(countedCanonicalSixAverage 6 a).2+(countedCanonicalSixAverage 24 f).2+
        (BinaryRational.countedOperation .add (countedCanonicalSixAverage 6 a).1 (countedCanonicalSixAverage 24 f).1).2+5≤_
      simp only [sixSampleTreeWork,Nat.mul_add]
      dsimp only [q,a] at *
      rw [hW] at *
      omega

end CountedPlannerRecursion
end ProphetSecretary.Statistics
