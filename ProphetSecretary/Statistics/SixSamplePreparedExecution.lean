import ProphetSecretary.Statistics.ScalarPlannerWorkTree
import ProphetSecretary.Analysis.SixSampleExecution

/-! # Prepared arithmetic execution of the six-sample recursion -/

open scoped BigOperators

namespace ProphetSecretary.Statistics.CountedPlannerRecursion
open ProphetSecretary.Analysis

variable {State Context Seed Transition Value : Type*} [Field Value]

def sixEstimate (D : CountedPlannerRecursion State Context Seed Transition Value) :
    (r : ℕ) → State → SixSampleTree Seed r → Value × ℕ
  | 0,x,.zero =>
    let q := D.prepare x
    (if q.1.empty then q.1.emptyValue else q.1.offset,q.2+2)
  | 1,x,.one transition =>
    let q := D.prepare x
    if q.1.empty then (q.1.emptyValue,q.2+2) else
      let a := Vector.ofFn fun j : Fin 6 =>
        let y := D.sample q.1.context (transition j)
        let child := D.child q.1.context y.1
        let v := sixEstimate D 0 child.1 .zero
        let pay := D.payoff q.1.context y.1 v.1
        (pay.1,(y.2+child.2)+v.2+pay.2+8)
      (q.1.offset+(1/24)*∑ j : Fin 6,(a.get j).1,q.2+(∑ j : Fin 6,(a.get j).2)+20)
  | r+2,x,.step previous transition upper lower =>
    let q := D.prepare x
    if q.1.empty then (q.1.emptyValue,q.2+2) else
      let a := Vector.ofFn fun j : Fin 6 => sixEstimate D (r+1) x (previous j)
      let b := Vector.ofFn fun j : Fin 6 =>
        let y := D.sample q.1.context (transition j)
        let child := D.child q.1.context y.1
        let u := sixEstimate D (r+1) child.1 (upper j)
        let l := sixEstimate D r child.1 (lower j)
        let up := D.payoff q.1.context y.1 u.1
        let lo := D.payoff q.1.context y.1 l.1
        (up.1-lo.1,(y.2+child.2)+u.2+l.2+up.2+lo.2+8)
      ((1/6)*(∑ j : Fin 6,(a.get j).1)+(1/24)*(∑ j : Fin 6,(b.get j).1),
        q.2+(∑ j : Fin 6,(a.get j).2)+(∑ j : Fin 6,(b.get j).2)+40)

def sixFrameWork (D : CountedPlannerRecursion State Context Seed Transition Value) (x : State) : ℕ := (D.prepare x).2

def sixSampleWork (D : CountedPlannerRecursion State Context Seed Transition Value) (x : State) (s : Seed) : ℕ :=
  let q := (D.prepare x).1.context
  let y := D.sample q s
  y.2+(D.child q y.1).2

def sixPayoffWork (D : CountedPlannerRecursion State Context Seed Transition Value) (x : State) (o : Transition) (a : Value) : ℕ :=
  (D.payoff (D.prepare x).1.context o a).2

private lemma sixGet {A : Type*} (f : Fin 6 → A) (j : Fin 6) : (Vector.ofFn f).get j=f j := by simp [Vector.get]

lemma sixEstimate_eq_counted (D : CountedPlannerRecursion State Context Seed Transition Value)
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) :
    D.sixEstimate r x t=countedSixSampleEstimate D.toRecursion D.sixFrameWork D.sixSampleWork D.sixPayoffWork r x t := by
  induction t generalizing x with
  | zero => rfl
  | one s =>
    simp only [sixEstimate,countedSixSampleEstimate,toRecursion,sixFrameWork,sixSampleWork,sixPayoffWork]
  | step p s u l hp hu hl =>
    simp only [sixEstimate,countedSixSampleEstimate,toRecursion,sixFrameWork,sixSampleWork,sixPayoffWork] at hp hu hl ⊢
    split_ifs
    · rfl
    · simp only [sixGet,hp,hu,hl]

lemma sixEstimate_value (D : CountedPlannerRecursion State Context Seed Transition Value)
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) :
    (D.sixEstimate r x t).1=sixSampleEstimate D.toRecursion r x t := by
  rw [sixEstimate_eq_counted,countedSixSampleEstimate_value]

end ProphetSecretary.Statistics.CountedPlannerRecursion
