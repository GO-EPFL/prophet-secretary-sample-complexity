import ProphetSecretary.Statistics.CountedFiniteExtrema
import ProphetSecretary.Statistics.SharedPilotLearner

/-! # Counted preparation from the single shared pilot

The tagged maximum of each pilot row is stored once. Its minimum is the
cutoff and its `ceil(m/256)`-th largest entry fixes the scale. The two fresh
blocks use the exact retained, clipped and normalized observations.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability ProphetSecretary.Statistics.Calibration
variable {n m : ℕ}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

structure CountedStatistics (K : Type*) where
  cutoff : K × K
  scale : K
  work : ℕ

section OrderedField
variable {K : Type*} [Field K] [LinearOrder K]

def countedStatistics (hm : 1≤m) (a : Fin m → Fin n → K × K) : CountedStatistics K :=
  if hn : 0<n then
    let rows : Vector (Lex (K × K) × ℕ) m := Vector.ofFn fun r =>
      countedFiniteMaximum hn (fun i => toLex (a r i))
    let values := fun r => (rows.get r).1
    let c := countedFiniteMinimum (show 0<m by omega) values
    let k : Fin m := ⟨scaleRank m-1,by have hp := scaleRank_pos hm; have hl := scaleRank_le hm; omega⟩
    let s := countedOrderStatistic k values
    ⟨ofLex c.1,max 0 (ofLex s.1).1,4*(c.2+s.2+(∑ r,(rows.get r).2)+m+5)⟩
  else ⟨(0,0),0,1⟩

def statisticsWorkBound (n m : ℕ) : ℕ := 32*(m+1)^2+32*(m+1)*(n+1)+32

lemma countedStatistics_work (hm : 1≤m) (a : Fin m → Fin n → K × K) :
    (countedStatistics hm a).work≤statisticsWorkBound n m := by
  unfold countedStatistics
  split_ifs with hn
  · dsimp only
    simp only [vector_get_ofFn,countedFiniteMinimum,countedFiniteMaximum_work,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hSort := countedOrderStatistic_work
      (⟨scaleRank m-1,by have hp := scaleRank_pos hm; have hl := scaleRank_le hm; omega⟩ : Fin m)
      (fun r => (countedFiniteMaximum hn (fun i => toLex (a r i))).1)
    unfold statisticsWorkBound
    nlinarith only [hSort]
  · unfold statisticsWorkBound
    change 1≤_
    exact Nat.succ_le_of_lt (by positivity)

def countedRetain (t z : K × K) : K :=
  if (toLex t : Lex (K × K))<toLex z then z.1 else 0

def countedUnitDisplay (H : K) (t z : K × K) : K × ℕ :=
  (max 0 (min 1 (countedRetain t z/H)),12)

structure CountedPreparation (K : Type*) (n m : ℕ) where
  cutoff : K × K
  scale : K
  displayed : Fin n → Fin (2*m) → K
  work : ℕ

def countedPrepare (hm : 1≤m) (pilot : Fin m → Fin n → K × K)
    (inner : Fin (2*m) → Fin n → K × K) : CountedPreparation K n m :=
  let s := countedStatistics hm pilot
  let data : Vector (Vector (K × ℕ) (2*m)) n := Vector.ofFn fun i =>
    Vector.ofFn fun r => countedUnitDisplay (128*s.scale) s.cutoff (inner r i)
  ⟨s.cutoff,s.scale,fun i r => ((data.get i).get r).1,
    s.work+(∑ i : Fin n,∑ r : Fin (2*m),(((data.get i).get r).2+3))+4⟩

def preparationWorkBound (n m : ℕ) : ℕ := statisticsWorkBound n m+30*n*m+4

lemma countedPrepare_work (hm : 1≤m) (pilot : Fin m → Fin n → K × K)
    (inner : Fin (2*m) → Fin n → K × K) :
    (countedPrepare hm pilot inner).work≤preparationWorkBound n m := by
  have hs := countedStatistics_work hm pilot
  unfold countedPrepare
  dsimp only
  simp only [vector_get_ofFn,countedUnitDisplay,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold preparationWorkBound
  nlinarith only [hs]
end OrderedField

lemma countedRetain_value (t z : ℝ × ℝ) : countedRetain t z=retainAboveTag t z := by
  unfold countedRetain retainAboveTag
  by_cases h : taggedAbove t z <;> simp only [← taggedAbove_iff_lex_lt,h,if_true,if_false]

lemma countedUnitDisplay_value (H : ℝ) (t z : ℝ × ℝ) :
    (countedUnitDisplay H t z).1=unitDisplay H (retainAboveTag t z) := by
  simp only [countedUnitDisplay,countedRetain_value,unitDisplay]

lemma countedStatistics_cutoff (hm : 1≤m) (a : Fin m → Fin n → ℝ × ℝ) :
    (countedStatistics hm a).cutoff=ofLex (outerCutoffTaggedRows m hm a) := by
  unfold countedStatistics outerCutoffTaggedRows
  split_ifs
  · simp only [vector_get_ofFn,countedFiniteMinimum_value,countedFiniteMaximum_value,outerTaggedMaximum]
  · rfl

lemma countedStatistics_scale (hm : 1≤m) (p : Reservoir n m × (Fin m → Fin n → ℝ)) :
    (countedStatistics hm (taggedTrainingRows p.1 p.2)).scale=scaleValue hm p := by
  unfold countedStatistics scaleValue
  split_ifs with hn
  · simp only [vector_get_ofFn,countedOrderStatistic_value,countedFiniteMaximum_value]
    have hr : scaleRank m-1+1=scaleRank m := by have h := scaleRank_pos hm; omega
    simp only [hr,scaleTagged,outerTaggedMaximum]
  · rfl

noncomputable def prepareInput (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) : CountedPreparation ℝ n m :=
  let a := pilotInput L p
  let y := (trainingBlocks n m p.1).2
  countedPrepare hm (taggedTrainingRows a.1 a.2) (taggedTrainingRows y p.2.2.1)

lemma prepareInput_cutoff (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) :
    (prepareInput hm L p).cutoff=cutoffAt hm L p := by
  exact countedStatistics_cutoff hm _

lemma prepareInput_scale (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) :
    (prepareInput hm L p).scale=scaleAt hm L p := by
  exact countedStatistics_scale hm _

lemma prepareInput_displayed (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) :
    (prepareInput hm L p).displayed=innerTraining hm L p := by
  funext i r
  simp only [prepareInput,countedPrepare,vector_get_ofFn,countedUnitDisplay_value,
    countedStatistics_scale,countedStatistics_cutoff]
  rfl

/-- Direct array access to the pilot and the two fresh blocks. -/
def rawBlocks {K : Type*} (y : Fin n → Fin (sampleBudget m) → K) :
    (Fin n → Fin m → K) × (Fin n → Fin (2*m) → K) :=
  (fun i r => y i (Fin.castAdd (2*m) r),fun i r => y i (Fin.natAdd m r))

lemma rawBlocks_real (y : Reservoir n (sampleBudget m)) : rawBlocks y=trainingBlocks n m y := rfl

def countedRawPrepare {K : Type*} [Field K] [LinearOrder K] (hm : 1≤m)
    (y : Fin n → Fin (sampleBudget m) → K) (pilotTags : Fin m → Fin n → K)
    (innerTags : Fin (2*m) → Fin n → K) : CountedPreparation K n m :=
  let a := rawBlocks y
  countedPrepare hm (fun r i => (a.1 i r,pilotTags r i)) (fun r i => (a.2 i r,innerTags r i))

lemma countedRawPrepare_real (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L) :
    countedRawPrepare hm p.1 p.2.1 p.2.2.1=prepareInput hm L p := rfl

end ProphetSecretary.Statistics.SharedPilot
