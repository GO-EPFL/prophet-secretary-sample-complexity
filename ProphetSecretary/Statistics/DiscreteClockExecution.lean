import ProphetSecretary.Statistics.DiscreteRankValidation
import ProphetSecretary.Probability.CountedArrivalOrder

/-! # Agreement of arithmetic validation with continuous-clock execution -/

open Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n m J : ℕ} {PSeed : Type}

private lemma discreteClockAnnotations_id {P : Type} (π : Policy P n) : π.withClockAnnotations id=π := by
  have h (H : History n) : annotateClockHistory id H=H := by
    funext i
    cases he : H i <;> simp [annotateClockHistory,he]
  cases π
  simp only [Policy.withClockAnnotations,id_eq,h]

private lemma discreteTerminalClockReport_id : terminalClockReport id=id := by
  funext t
  by_cases h : t=1 <;> simp [terminalClockReport,h]

lemma sortedDiscreteDuration_eq (lo hi : ℝ) (estimate : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (x u : Fin n → ℝ) (r : PolicyQueryArray n J PSeed) (j : Fin (J+1))
    (hu : Function.Injective u) (hUnit : ∀ i,u i∈Ico (0:ℝ) 1) :
    let p := (countedArrivalOrder u).1
    let s := u ∘ p
    (preparedDiscretePolicy lo hi estimate (q,j)).clockToRank.reportedDuration (s,r) p x s=
      discreteValidationTimes lo hi estimate q (x,u,r) j := by
  dsimp only
  let p := (countedArrivalOrder u).1
  let s := u ∘ p
  let π := preparedDiscretePolicy lo hi estimate (q,j)
  have hs : StrictMono s := (countedArrivalOrder_monotone u).strictMono_of_injective (hu.comp p.injective)
  have hs1 (k : Fin n) : s k<1 := (hUnit _).2
  have hRecon : Instance.reconstructClocks (s,p)=u := by
    funext i
    change u (p (p.symm i))=u i
    rw [p.apply_symm_apply]
  have hRem : (fun i => unitRemaining (1-u i))=u := by
    funext i
    simp only [unitRemaining,sub_sub_cancel,min_eq_right (hUnit i).2.le,max_eq_right (hUnit i).1]
  have h := π.withClockAnnotations_report_eq_rank id r s hs hs1 p x
  rw [discreteClockAnnotations_id,discreteTerminalClockReport_id,id_eq,hRecon,Function.id_comp] at h
  unfold discreteValidationTimes
  rw [hRem]
  exact h.symm

lemma countedSortedDiscreteValidation_duration (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed) (work : Finset (Fin n) → ℝ → ℝ → PSeed → ℕ)
    (q : Reservoir n m) (x u : Fin n → ℝ) (r : PolicyQueryArray n J PSeed) (j : Fin (J+1))
    (hu : Function.Injective u) (hUnit : ∀ i,u i∈Ico (0:ℝ) 1) :
    let p := (countedArrivalOrder u).1
    let s := u ∘ p
    let a := calibratedReservoir q
    let out := countedRankValidationMemo (familyCoefficient lo hi J)
      (fun A v z b => (estimate a A v z b,work A v z b)) a false p x s r
    (out.1[j.val]?).getD 1=discreteValidationTimes lo hi estimate q (x,u,r) j := by
  dsimp only
  let p := (countedArrivalOrder u).1
  let s := u ∘ p
  let a := calibratedReservoir q
  let out := countedRankValidationMemo (familyCoefficient lo hi J)
    (fun A v z b => (estimate a A v z b,work A v z b)) a false p x s r
  have hsize : out.1.size=J+1 := countedRankValidationMemo_size _ _ _ _ _ _ _ _
  have hj : j.val<out.1.size := hsize.symm ▸ j.isLt
  rw [Array.getElem?_eq_getElem hj,Option.getD_some]
  exact (countedRankDiscreteValidationMemo_eq_reportedDuration lo hi estimate work q p x s r j).trans
    (sortedDiscreteDuration_eq lo hi estimate q x u r j hu hUnit)

end ProphetSecretary.Statistics.Calibration
