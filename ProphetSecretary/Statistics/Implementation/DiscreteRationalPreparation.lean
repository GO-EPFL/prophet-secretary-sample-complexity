import ProphetSecretary.Statistics.Implementation.CountedDiscretePreparation
import ProphetSecretary.Statistics.Implementation.CalibrationExecutionCast

/-! # Rational-to-real interpretation of the discrete calibration loops -/

open scoped Classical BigOperators

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

variable {n m J : ℕ} {TSeed PSeed : Type}

private lemma discreteCastFoldMin (l : List ℚ) (a : ℚ) :
    ((l.foldl min a:ℚ):ℝ)=(l.map (fun x : ℚ => (x:ℝ))).foldl min (a:ℝ) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons,List.map_cons,ih,Rat.cast_min]

lemma discreteStoredInput_ratCast (cutoff : ℚ) (q : Fin n → Fin m → ℚ) :
    discreteStoredInput (cutoff:ℝ) (calibrationRowsCast q)=calibrationRowsCast (discreteStoredInput cutoff q) := by
  have hRows : plannerRowsRatCast (plannerStoredRows q)=plannerStoredRows (calibrationRowsCast q) :=
    plannerRowsRatCast_ofFn q
  have hp (i : Fin n) : plannerProbabilityRead
      (countedPlannerProbabilities (plannerStoredRows (calibrationRowsCast q))).1 i=
      ((plannerProbabilityRead (countedPlannerProbabilities (plannerStoredRows q)).1 i:ℚ):ℝ) := by
    rw [←hRows]
    exact plannerProbabilityRead_ratCast _ i
  have hL : (∑ i : Fin n,plannerProbabilityRead
      (countedPlannerProbabilities (plannerStoredRows (calibrationRowsCast q))).1 i)=
      ((∑ i : Fin n,plannerProbabilityRead (countedPlannerProbabilities (plannerStoredRows q)).1 i:ℚ):ℝ) := by
    simp only [hp,Rat.cast_sum]
  unfold discreteStoredInput
  dsimp only
  rw [hL]
  have hPred : (((∑ i : Fin n,plannerProbabilityRead (countedPlannerProbabilities (plannerStoredRows q)).1 i):ℚ):ℝ)≤(cutoff:ℝ) ↔
      (∑ i : Fin n,plannerProbabilityRead (countedPlannerProbabilities (plannerStoredRows q)).1 i)≤cutoff := Rat.cast_le
  by_cases h : (∑ i : Fin n,plannerProbabilityRead (countedPlannerProbabilities (plannerStoredRows q)).1 i)≤cutoff
  · rw [if_pos (hPred.mpr h),if_pos h]
  · rw [if_neg (mt hPred.mp h),if_neg h]
    funext i j
    simp only [calibrationRowsCast,Rat.cast_zero]

lemma countedDiscreteTarget_ratCast (M : ℚ) (z : Fin (J+1) → ℚ) (m : ℕ)
    (target : ℚ → TSeed → ℚ × ℕ) (targetR : ℝ → TSeed → ℝ × ℕ)
    (hT : ∀ z s,((target z s).1:ℝ)=(targetR (z:ℝ) s).1) (rT : Fin (J+1) → TSeed) :
    ((countedDiscreteTarget M z m target rT).1:ℝ)=
      (countedDiscreteTarget (M:ℝ) (fun j => (z j:ℝ)) m targetR rT).1 := by
  unfold countedDiscreteTarget
  dsimp only
  rw [Rat.cast_max,countedDiscreteMinimum_value,discreteCastFoldMin,countedDiscreteMinimum_value]
  simp only [List.map_ofFn,Function.comp_def,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_natCast,hT]

lemma countedDiscreteCategory_ratCast (t : Fin (J+1) → ℚ) (u : ℚ) :
    countedDiscreteCategory (fun j => (t j:ℝ)) (u:ℝ)=countedDiscreteCategory t u := by
  simp only [countedDiscreteCategory,Rat.cast_le]

lemma countedValidationRank_ratCast (m : ℕ) (ρ : ℚ) :
    countedValidationRank m (ρ:ℝ)=countedValidationRank m ρ := by
  unfold countedValidationRank
  have h := countedKnotScan_ratCast (fun j : ℕ => (j:ℚ)) ((m:ℚ)*ρ) 0 m
  simp only [Rat.cast_natCast,Rat.cast_mul] at h
  rw [h]

lemma countedDiscreteSelection_ratCast (c : Fin m → Fin (J+2)) (ρ : ℚ) :
    countedDiscreteSelection c (ρ:ℝ)=countedDiscreteSelection c ρ := by
  unfold countedDiscreteSelection
  simp only [countedValidationRank_ratCast]

noncomputable def discreteRankProfileRatCast (d : CalibrationRankProfile n J ℚ PSeed) :
    CalibrationRankProfile n J ℝ PSeed :=
  (d.1,(fun i => (d.2.1 i:ℝ)),(fun k => (d.2.2.1 k:ℝ)),d.2.2.2)

private lemma discreteRatGet {A : Type*} {c : ℕ} (f : Fin c → A) (i : Fin c) : (Vector.ofFn f).get i=f i := by
  simp [Vector.get]

lemma countedDiscretePreparation_ratCast (lo hi cutoff : ℚ)
    (target : (Fin n → Fin m → ℚ) → ℚ → TSeed → ℚ × ℕ)
    (targetR : Reservoir n m → ℝ → TSeed → ℝ × ℕ)
    (hT : ∀ q z s,((target q z s).1:ℝ)=(targetR (calibrationRowsCast q) (z:ℝ) s).1)
    (estimate : (Fin n → Fin m → ℚ) → Finset (Fin n) → ℚ → ℚ → PSeed → ℚ × ℕ)
    (estimateR : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (hP : ∀ q A u z s,((estimate q A u z s).1:ℝ)=(estimateR (calibrationRowsCast q) A (u:ℝ) (z:ℝ) s).1)
    (q : Fin n → Fin m → ℚ) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J ℚ PSeed) (coin : Fin m → ℚ) :
    (countedDiscretePreparation lo hi cutoff target estimate q rT profile coin).selected=
      (countedDiscretePreparation (lo:ℝ) (hi:ℝ) (cutoff:ℝ) targetR estimateR (calibrationRowsCast q) rT
        (fun l => discreteRankProfileRatCast (profile l)) (fun l => (coin l:ℝ))).selected := by
  let data := discreteStoredInput cutoff q
  let z := storedCalibrationCoefficient J lo hi
  let zR := storedCalibrationCoefficient J (lo:ℝ) (hi:ℝ)
  let MQ := countedEmpiricalMaximum (empiricalStoredRows data)
  let MR := countedEmpiricalMaximum (empiricalStoredRows (calibrationRowsCast data))
  let rhoQ := countedDiscreteTarget MQ.1 (fun j : Fin (J+1) => z j.val) m (target data) rT
  let rhoR := countedDiscreteTarget MR.1 (fun j : Fin (J+1) => zR j.val) m (targetR (calibrationRowsCast data)) rT
  let rowQ := fun l : Fin m => let v := profile l
    countedRankValidationMemo z (estimate data) data false v.1 v.2.1 v.2.2.1 v.2.2.2
  let rowR := fun l : Fin m => let v := discreteRankProfileRatCast (profile l)
    countedRankValidationMemo zR (estimateR (calibrationRowsCast data)) (calibrationRowsCast data) false v.1 v.2.1 v.2.2.1 v.2.2.2
  let catQ := fun l : Fin m => (countedDiscreteCategory
    (fun j : Fin (J+1) => ((rowQ l).1[j.val]?).getD 1) (coin l)).1
  let catR := fun l : Fin m => (countedDiscreteCategory
    (fun j : Fin (J+1) => ((rowR l).1[j.val]?).getD 1) (coin l:ℝ)).1
  have hz : (fun k => (z k:ℝ))=zR := funext (storedCalibrationCoefficient_ratCast J lo hi)
  have hM : MR.1=(MQ.1:ℝ) := (countedEmpiricalMaximum_ratCast data).symm
  have hRho : (rhoQ.1:ℝ)=rhoR.1 := by
    dsimp only [rhoQ,rhoR]
    rw [hM,←hz]
    exact countedDiscreteTarget_ratCast MQ.1 _ m (target data) _ (hT data) rT
  have hRows (l : Fin m) : calibrationArrayCast (rowQ l).1=(rowR l).1 := by
    dsimp only [rowQ,rowR,discreteRankProfileRatCast]
    rw [←hz]
    exact countedRankValidationMemo_ratCast z (estimate data) _ (hP data) data false _ _ _ _
  have hCat : catQ=catR := by
    funext l
    have hTimes : (fun j : Fin (J+1) => (((rowQ l).1[j.val]?.getD 1:ℚ):ℝ))=
        fun j : Fin (J+1) => ((rowR l).1[j.val]?).getD 1 := by
      funext j
      rw [calibrationArrayCast_getD,hRows]
      simp only [Rat.cast_one]
    dsimp only [catQ,catR]
    rw [←hTimes,countedDiscreteCategory_ratCast]
  simp only [countedDiscretePreparation,discreteRatGet]
  have hData := discreteStoredInput_ratCast cutoff q
  simp only [discreteStoredInput] at hData
  rw [hData]
  change (countedDiscreteSelection catQ rhoQ.1).1=(countedDiscreteSelection catR rhoR.1).1
  rw [←hRho,countedDiscreteSelection_ratCast,hCat]

end ProphetSecretary.Statistics.Calibration
