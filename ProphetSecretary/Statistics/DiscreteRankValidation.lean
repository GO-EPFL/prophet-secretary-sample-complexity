import ProphetSecretary.Statistics.RankValidationMemo
import ProphetSecretary.Statistics.DiscretePreparedPolicy

/-! # Rank-ordered execution of the discrete policy family -/

open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n m J : ℕ} {PSeed : Type}

lemma rankDiscreteMemoAccepts_eq_action (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed)
    (work : Finset (Fin n) → ℝ → ℝ → PSeed → ℕ)
    (q : Reservoir n m) (p : Equiv.Perm (Fin n)) (x s : Fin n → ℝ)
    (r : PolicyQueryArray n J PSeed) (k : Fin n) (j : Fin (J+1)) :
    let a := calibratedReservoir q
    let z := familyCoefficient lo hi J
    let table := Array.ofFn (countedRankPrefixRow z
      (fun A u c b => (estimate a A u c b,work A u c b)) a p s r)
    rankMemoAccepts z false (table.map Prod.fst) x s p j k=
      (preparedDiscretePolicy lo hi estimate (q,j)).clockToRank.action (s,r) p x (p k) := by
  let a := calibratedReservoir q
  let H := rankAnnotatedHistory p x s k
  let z := familyCoefficient lo hi J
  let call := fun A u c b => (estimate a A u c b,work A u c b)
  let table := Array.ofFn (countedRankPrefixRow z call a p s r)
  change rankMemoAccepts z false (table.map Prod.fst) x s p j k=
    (cappedHistoryThresholdPolicy (familyThreshold lo hi estimate j)).decide (a,r)
      (s (p.symm (p k))) (p k) (x (p k)) (rankAnnotatedHistory p x s (p.symm (p k)))
  rw [Equiv.symm_apply_apply]
  simp only [rankMemoAccepts,Bool.false_eq_true,if_false,cappedHistoryThresholdPolicy]
  have hSize : k.val<(table.map Prod.fst).size := by simp [table]
  rw [Array.getElem?_eq_getElem hSize,Option.getD_some]
  simp only [table,Array.getElem_map,Array.getElem_ofFn,Fin.eta]
  have hRow : (countedRankPrefixRow z call a p s r k).1 =
      (validationPrefix J (familyQuery lo hi estimate (a,r) (s k) (p k) H)).toArray :=
    countedRankPrefixRow_value lo hi estimate work a p x s r k
  rw [hRow]
  have hS : j.val < (validationPrefix J (familyQuery lo hi estimate (a,r) (s k) (p k) H)).toArray.size := by
    rw [List.size_toArray,validationPrefix_length]
    exact j.isLt
  rw [Array.getElem?_eq_getElem hS,Option.getD_some,List.getElem_toArray,
    validationPrefix_get J _ j.val (by omega)]
  rfl

theorem countedRankDiscreteValidationMemo_eq_reportedDuration (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed)
    (work : Finset (Fin n) → ℝ → ℝ → PSeed → ℕ)
    (q : Reservoir n m) (p : Equiv.Perm (Fin n)) (x s : Fin n → ℝ)
    (r : PolicyQueryArray n J PSeed) (j : Fin (J+1)) :
    let a := calibratedReservoir q
    let result := countedRankValidationMemo (familyCoefficient lo hi J)
      (fun A u z b => (estimate a A u z b,work A u z b)) a false p x s r
    result.1[j.val]'(by
      have hS : result.1.size=J+1 := countedRankValidationMemo_size _ _ _ _ _ _ _ _
      rw [hS]
      exact j.isLt) =
      (preparedDiscretePolicy lo hi estimate (q,j)).clockToRank.reportedDuration (s,r) p x s := by
  let π := (preparedDiscretePolicy lo hi estimate (q,j)).clockToRank
  let a (k : Fin n) := π.action (s,r) p x (p k)
  simp only [countedRankValidationMemo,Bool.false_eq_true,if_false,Array.getElem_ofFn]
  simp only [rankDiscreteMemoAccepts_eq_action]
  change ((List.finRange n).find? a).elim 1 s=π.reportedDuration (s,r) p x s
  cases h : (List.finRange n).find? a with
  | none =>
    simp only [Option.elim_none]
    apply Eq.symm
    apply π.reportedDuration_eq_one_of_no_selection
    intro i hi
    have hA := List.find?_eq_none.mp h (p.symm i) (List.mem_finRange _)
    have hAct := (π.mem_accepted (s,r) p x i).mp hi.1
    apply hA
    simpa only [a,Equiv.apply_symm_apply] using hAct
  | some k =>
    simp only [Option.elim_some]
    apply Eq.symm
    have hFirst := List.find?_eq_some_iff_getElem.mp h
    have hSel : π.Selects (s,r) p x (p k) := by
      refine ⟨(π.mem_accepted (s,r) p x (p k)).mpr hFirst.1,?_⟩
      intro i hi
      rw [Equiv.symm_apply_apply]
      by_contra hn
      have hlt : p.symm i<k := lt_of_not_ge hn
      obtain ⟨l,hl,hEq,hBefore⟩ := hFirst.2
      have hIndex : l=k.val := by simpa only [List.getElem_finRange,Fin.val_cast] using congrArg Fin.val hEq
      have hBefore' := hBefore (p.symm i).val (by rw [hIndex]; exact hlt)
      have hAct := (π.mem_accepted (s,r) p x i).mp hi
      have hIdx : ((List.finRange n)[(p.symm i).val]'(by simp)) = p.symm i := by
        apply Fin.ext
        simp [List.getElem_finRange]
      rw [hIdx] at hBefore'
      have hFalse : ¬a (p.symm i) := by simpa using hBefore'
      exact hFalse (by simpa only [a,Equiv.apply_symm_apply] using hAct)
    simpa only [Equiv.symm_apply_apply] using π.reportedDuration_eq_of_selects (s,r) p x s hSel

end ProphetSecretary.Statistics.Calibration
