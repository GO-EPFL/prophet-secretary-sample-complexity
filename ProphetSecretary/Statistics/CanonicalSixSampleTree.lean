import ProphetSecretary.Statistics.CanonicalBitArrayWork
import ProphetSecretary.Statistics.SixSamplePreparedExecution

/-! # Six-sample averaging with executed binary arithmetic -/

open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

def countedCanonicalSixAverage (den : BinaryRational) (f : Fin 6 → BinaryRational × ℕ) : BinaryRational × ℕ :=
  let s := countedCanonicalArraySum f
  let q := BinaryRational.countedOperation .div s.1 den
  (q.1,s.2+q.2+3)

lemma countedCanonicalSixAverage_value (den : BinaryRational) (f : Fin 6 → BinaryRational × ℕ) :
    (countedCanonicalSixAverage den f).1=(1/den)*∑ j : Fin 6,(f j).1 := by
  simp only [countedCanonicalSixAverage,BinaryRational.countedOperation_value,BinaryRational.applyOperation,
    countedCanonicalArraySum_value]
  ring

lemma countedCanonicalSixAverage_height (den : BinaryRational) (f : Fin 6 → BinaryRational × ℕ)
    (B : ℕ) (hd : RationalHeight den.value 5) (hf : ∀ j,RationalHeight (f j).1.value B) :
    RationalHeight (countedCanonicalSixAverage den f).1.value (6*(B+1)+5) := by
  rw [countedCanonicalSixAverage_value]
  change RationalHeight (BinaryRational.valueHom ((1/den)*∑ j : Fin 6,(f j).1)) _
  rw [map_mul,map_div₀,map_one,map_sum]
  have hS := rationalHeight_sum Finset.univ (fun j => (f j).1.value) (fun _ => B) (fun j _ => hf j)
  have h := (rationalHeight_one.div hd).mul hS
  exact h.mono (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] ; omega)

lemma countedCanonicalSixAverage_work (den : BinaryRational) (f : Fin 6 → BinaryRational × ℕ)
    (B H : ℕ) (hd : RationalHeight den.value 5) (hf : ∀ j,RationalHeight (f j).1.value B)
    (hH : 6*(B+1)+5≤H) :
    (countedCanonicalSixAverage den f).2≤(∑ j : Fin 6,(f j).2)+
      binaryArrayCharge 13 B+3600*(H+2)^3+55 := by
  let s := countedCanonicalArraySum f
  have hS : RationalHeight s.1.value (6*(B+1)) := by
    rw [countedCanonicalArraySum_value]
    change RationalHeight (BinaryRational.valueHom (∑ j : Fin 6,(f j).1)) _
    rw [map_sum]
    change RationalHeight (∑ j : Fin 6,(f j).1.value) (6*(B+1))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      rationalHeight_sum Finset.univ (fun j => (f j).1.value) (fun _ => B) (fun j _ => hf j)
  have hs : s.2≤(∑ j : Fin 6,(f j).2)+52+binaryArrayCharge 13 B := countedCanonicalArraySum_work f B hf
  have hq := BinaryRational.countedOperation_work .div s.1 den H
    (hS.mono (by omega)) (hd.mono (by omega))
  change s.2+(BinaryRational.countedOperation .div s.1 den).2+3≤_
  omega

namespace CountedPlannerRecursion

variable {State Context Seed Transition : Type*}

def canonicalSixEstimate (D : CountedPlannerRecursion State Context Seed Transition BinaryRational) :
    (r : ℕ) → State → SixSampleTree Seed r → BinaryRational × ℕ
  | 0,x,.zero =>
    let q := D.prepare x
    (if q.1.empty then q.1.emptyValue else q.1.offset,q.2+2)
  | 1,x,.one s =>
    let q := D.prepare x
    if q.1.empty then (q.1.emptyValue,q.2+2) else
      let a := countedCanonicalSixAverage 24 fun j =>
        let y := D.sample q.1.context (s j)
        let child := D.child q.1.context y.1
        let v := canonicalSixEstimate D 0 child.1 .zero
        let pay := D.payoff q.1.context y.1 v.1
        (pay.1,y.2+child.2+v.2+pay.2+8)
      let v := BinaryRational.countedOperation .add q.1.offset a.1
      (v.1,q.2+a.2+v.2+3)
  | r+2,x,.step p s u l =>
    let q := D.prepare x
    if q.1.empty then (q.1.emptyValue,q.2+2) else
      let a := countedCanonicalSixAverage 6 (fun j => canonicalSixEstimate D (r+1) x (p j))
      let b := countedCanonicalSixAverage 24 fun j =>
        let y := D.sample q.1.context (s j)
        let child := D.child q.1.context y.1
        let plus := canonicalSixEstimate D (r+1) child.1 (u j)
        let minus := canonicalSixEstimate D r child.1 (l j)
        let ap := D.payoff q.1.context y.1 plus.1
        let am := D.payoff q.1.context y.1 minus.1
        let d := BinaryRational.countedOperation .sub ap.1 am.1
        (d.1,y.2+child.2+plus.2+minus.2+ap.2+am.2+d.2+6)
      let v := BinaryRational.countedOperation .add a.1 b.1
      (v.1,q.2+a.2+b.2+v.2+5)

lemma canonicalSixEstimate_value (D : CountedPlannerRecursion State Context Seed Transition BinaryRational)
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) :
    (D.canonicalSixEstimate r x t).1=(D.sixEstimate r x t).1 := by
  induction t generalizing x with
  | zero => rfl
  | one s =>
    simp only [canonicalSixEstimate,sixEstimate]
    split_ifs
    · rfl
    · simp only [countedCanonicalSixAverage_value,BinaryRational.countedOperation_value,
        BinaryRational.applyOperation]
      rfl
  | step p s u l hp hu hl =>
    simp only [canonicalSixEstimate,sixEstimate]
    split_ifs
    · rfl
    · simp only [countedCanonicalSixAverage_value,BinaryRational.countedOperation_value,
        BinaryRational.applyOperation,hp,hu,hl]
      rfl

end CountedPlannerRecursion
end ProphetSecretary.Statistics
