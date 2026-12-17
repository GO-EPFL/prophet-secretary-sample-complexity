import ProphetSecretary.Statistics.CalibratedKeyCalls
import ProphetSecretary.Statistics.CalibratedQueryExecution
import ProphetSecretary.Statistics.ScalarKeyArithmeticQuery

/-! # Executing a data-selected independent-key continuation query -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

abbrev SixSampleSeedBank (Seed : Type) (C R : ℕ) :=
  (j : Fin (R+1)) → Fin C → SixSampleTree Seed j.val

variable {n m : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma keyCalibrationListState_valid (A : Finset (Fin n)) (u z : ℝ) : scalarKeyValid (calibrationListState A u z) := by
  refine ⟨calibrationListState_nodup A u z,?_⟩
  have hs : (List.finRange n).Pairwise (·≤·) := by
    rw [←List.ofFn_id]
    change (List.ofFn (fun i : Fin n => i)).Pairwise (·≤·)
    exact (show Monotone (fun i : Fin n => i) from monotone_id).sortedLE_ofFn.pairwise
  exact hs.filter _

def countedKeyCalibrationBankCall (y : Fin n → Fin m → K) (x : ScalarPlannerListState n K)
    (R : ℕ) (h p : K) (HL : ∃ j : ℕ, (1/3 : K)^j ≤
      sixSamplePrecisionRatio (storedScalarPlannerWeight (calibrationStoredRows y) x) h)
    (HC : ∃ j : ℕ, (1/4 : K)^j ≤ p)
    (s : SixSampleSeedBank ((Fin n → K) × (Fin n → K)) (confidenceCopyCount p HC) R) :
    MedianCopiesResult K :=
  let rows := calibrationStoredRows y
  let prep := countedPlannerProbabilities rows
  let frame := countedScalarPlannerFrame (plannerProbabilityRead prep.1) x
  let level := countedSixSampleLevel frame.1.weight h HL
  let j : Fin (R+1) := ⟨min R level.1,Nat.lt_succ_of_le (min_le_left _ _)⟩
  let q := countedScalarKeyQueryAtLevel rows x j.val p HC (s j)
  {q with work := q.work+prep.2+frame.2+level.2+6*n*(m+1)+5}

lemma countedKeyCalibrationBankCall_value (y : Reservoir n m) (x : ScalarPlannerListState n ℝ)
    (hx : scalarKeyValid x) (R : ℕ) (h p : ℝ)
    (HL : ∃ j : ℕ, (1/3 : ℝ)^j ≤ sixSamplePrecisionRatio
      (storedScalarPlannerWeight (calibrationStoredRows y) x) h)
    (HC : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (s : ScalarKeySeedBank n R (confidenceCopyCount p HC)) :
    (countedKeyCalibrationBankCall y x R h p HL HC s).value =
      scalarKeyBankQuery R h p HC y (scalarPlannerListInterpret x) s := by
  let q := scalarPlannerClampRows (k := fun _ => m) y
  let β := storedScalarPlannerWeight (calibrationStoredRows y) x
  let l := (countedSixSampleLevel β h HL).1
  let j : Fin (R+1) := ⟨min R l,Nat.lt_succ_of_le (min_le_left _ _)⟩
  change (countedScalarKeyQueryAtLevel (plannerStoredRows q) x j.val p HC (s j)).value = _
  rw [countedScalarKeyQueryAtLevel_value q x hx]
  have hβ : β=scalarPlannerWeight q (scalarPlannerListInterpret x).1 :=
    storedScalarPlannerWeight_value q x hx.1
  have hLevel : scalarKeyLevel (scalarPlannerWeight q (scalarPlannerListInterpret x).1) h = l := by
    rw [← hβ,scalarKeyLevel,dif_pos HL]
  have hj : boundedScalarKeyLevel R h q (scalarPlannerListInterpret x).1 = j := by
    apply Fin.ext
    change min R (scalarKeyLevel (scalarPlannerWeight q (scalarPlannerListInterpret x).1) h) = min R l
    rw [hLevel]
  unfold scalarKeyBankQuery
  dsimp only
  rw [hj]

def keyCalibrationBankCallBound (n m R C : ℕ) : ℕ :=
  46*(n+1)*(m+1)+80*(n+1) +
    C*(100*(scalarKeyPrimitiveBound n m+1)*13^R+3)+10*(C+1)^2+3*R+31

theorem countedKeyCalibrationBankCall_work (y : Fin n → Fin m → K) (x : ScalarPlannerListState n K)
    (hx : scalarKeyValid x) (R : ℕ) (h p : K)
    (HL : ∃ j : ℕ, (1/3 : K)^j ≤ sixSamplePrecisionRatio
      (storedScalarPlannerWeight (calibrationStoredRows y) x) h)
    (HC : ∃ j : ℕ, (1/4 : K)^j ≤ p)
    (s : SixSampleSeedBank ((Fin n → K) × (Fin n → K)) (confidenceCopyCount p HC) R)
    (hR : (countedSixSampleLevel (storedScalarPlannerWeight (calibrationStoredRows y) x) h HL).1≤R) :
    (countedKeyCalibrationBankCall y x R h p HL HC s).work ≤
      keyCalibrationBankCallBound n m R (confidenceCopyCount p HC) := by
  let rows := calibrationStoredRows y
  let prep := countedPlannerProbabilities rows
  let frame := countedScalarPlannerFrame (plannerProbabilityRead prep.1) x
  let lev := countedSixSampleLevel frame.1.weight h HL
  let j : Fin (R+1) := ⟨min R lev.1,Nat.lt_succ_of_le (min_le_left _ _)⟩
  let C := confidenceCopyCount p HC
  have hRows (i : Fin n) : (rows.get i).length≤m := by
    simp [rows,calibrationStoredRows]
  have hp := countedPlannerProbabilities_work rows m hRows
  have hf := countedScalarPlannerFrame_work (plannerProbabilityRead prep.1) x hx.1
  have hL := (countedSixSampleLevel_work frame.1.weight h HL).trans (show 3*lev.1+9≤3*R+9 by
    change lev.1≤R at hR
    omega)
  have hQ := countedScalarKeyQueryAtLevel_work rows m hRows x hx j.val p HC (s j)
  have hQ' : (countedScalarKeyQueryAtLevel rows x j.val p HC (s j)).work ≤
      20*(n+1)*(m+1)+40*(n+1)+C*(100*(scalarKeyPrimitiveBound n m+1)*13^R+3)+10*(C+1)^2+5 := by
    have hPow : (13 : ℕ)^j.val≤13^R :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)
    have hW := Nat.mul_le_mul_left C (Nat.add_le_add_right
      (Nat.mul_le_mul_left (100*(scalarKeyPrimitiveBound n m+1)) hPow) 3)
    change (countedScalarKeyQueryAtLevel rows x j.val p HC (s j)).work≤
      20*(n+1)*(m+1)+40*(n+1)+C*(100*(scalarKeyPrimitiveBound n m+1)*13^j.val+3)+10*(C+1)^2+5 at hQ
    omega
  have hClamp : 6*n*(m+1)≤6*(n+1)*(m+1) := by gcongr; omega
  change (countedScalarKeyQueryAtLevel rows x j.val p HC (s j)).work +
    prep.2+frame.2+lev.2+6*n*(m+1)+5 ≤ _
  unfold keyCalibrationBankCallBound
  change prep.2≤20*(n+1)*(m+1) at hp
  change frame.2≤40*(n+1) at hf
  change lev.2≤3*R+9 at hL
  change (countedScalarKeyQueryAtLevel rows x j.val p HC (s j)).work +
    prep.2+frame.2+lev.2+6*n*(m+1)+5 ≤
    46*(n+1)*(m+1)+80*(n+1)+(C*(100*(scalarKeyPrimitiveBound n m+1)*13^R+3))+
      10*(C+1)^2+3*R+31
  rw [show 46*(n+1)*(m+1) = 20*(n+1)*(m+1)+20*(n+1)*(m+1)+6*(n+1)*(m+1) by ring]
  omega

lemma countedKeyCalibrationBankCall_level_le [NeZero m] (y : Reservoir n m)
    (x : ScalarPlannerListState n ℝ) (hx : scalarKeyValid x) (h : ℝ) (hh : h∈Ioo (0 : ℝ) 1)
    (hCount : (totalEmpiricalInstance (scalarPlannerClampRows (k := fun _ => m) y)).positiveCount ≤ targetCountCutoff m)
    (HL : ∃ j : ℕ, (1/3 : ℝ)^j ≤ sixSamplePrecisionRatio
      (storedScalarPlannerWeight (calibrationStoredRows y) x) h) :
    (countedSixSampleLevel (storedScalarPlannerWeight (calibrationStoredRows y) x) h HL).1 ≤
      calibrationKeyPlannerLevel m h := by
  let q := scalarPlannerClampRows (k := fun _ => m) y
  let A := (scalarPlannerListInterpret x).1
  let β := scalarPlannerWeight q A
  have hb : storedScalarPlannerWeight (calibrationStoredRows y) x = β :=
    storedScalarPlannerWeight_value q x hx.1
  have hβ := scalarPlannerWeight_ge_one q A
  have hB := scalarPlannerWeight_le_calibrationBound q (fun i j => le_max_left _ _) hCount A
  have hErr := calibrationKeyPlannerLevel_error (zero_le_one.trans hβ) hB hh
  have hLevel : scalarKeyLevel β h =
      (countedSixSampleLevel (storedScalarPlannerWeight (calibrationStoredRows y) x) h HL).1 := by
    rw [← hb,scalarKeyLevel,dif_pos HL]
  rw [← hLevel]
  exact scalarKeyLevel_le_of_error hβ hh hErr

private lemma storedKeyCalibrationWeight_ge_one (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) :
    1≤storedScalarPlannerWeight (calibrationStoredRows y) (calibrationListState A u z) := by
  change 1≤storedScalarPlannerWeight (plannerStoredRows (scalarPlannerClampRows (k := fun _ => m) y))
    (calibrationListState A u z)
  rw [storedScalarPlannerWeight_value _ _ (calibrationListState_nodup A u z)]
  exact scalarPlannerWeight_ge_one _ _

noncomputable def countedRealKeyCalibrationCall (h p : ℝ) (hh : h∈Ioo (0 : ℝ) 1)
    (hp : p∈Ioo (0 : ℝ) 1) (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : CalibrationKeyPlannerSeed n m h p hp) : MedianCopiesResult ℝ :=
  let x := calibrationListState A u z
  let H := sixSamplePrecision_exists (storedKeyCalibrationWeight_ge_one y A u z) hh
  let q := countedKeyCalibrationBankCall y x (calibrationKeyPlannerLevel m h) h p H
    (exists_confidence_level hp.1 hp.2) s
  {q with work := q.work+(n+1)^2+3}

lemma countedRealKeyCalibrationCall_value (h p : ℝ) (hh : h∈Ioo (0 : ℝ) 1)
    (hp : p∈Ioo (0 : ℝ) 1) (y : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ)
    (s : CalibrationKeyPlannerSeed n m h p hp) :
    (countedRealKeyCalibrationCall h p hh hp y A u z s).value=calibrationKeyPlannerCall h p hp y A u z s := by
  unfold countedRealKeyCalibrationCall calibrationKeyPlannerCall
  dsimp only
  rw [countedKeyCalibrationBankCall_value _ _ (keyCalibrationListState_valid A u z),
    calibrationListState_interpret]

lemma countedRealKeyCalibrationCall_work [NeZero m] (h p : ℝ) (hh : h∈Ioo (0 : ℝ) 1)
    (hp : p∈Ioo (0 : ℝ) 1) (y : Reservoir n m)
    (hc : (totalEmpiricalInstance y).positiveCount≤targetCountCutoff m)
    (A : Finset (Fin n)) (u z : ℝ) (s : CalibrationKeyPlannerSeed n m h p hp) :
    (countedRealKeyCalibrationCall h p hh hp y A u z s).work ≤
      keyCalibrationBankCallBound n m (calibrationKeyPlannerLevel m h)
        (confidenceCopyCount p (exists_confidence_level hp.1 hp.2)) + (n+1)^2+3 := by
  let x := calibrationListState A u z
  let H := sixSamplePrecision_exists (storedKeyCalibrationWeight_ge_one y A u z) hh
  have hc' : (totalEmpiricalInstance (scalarPlannerClampRows (k := fun _ => m) y)).positiveCount≤
      targetCountCutoff m := by rw [calibrationClamped_positiveCount]; exact hc
  have hR := countedKeyCalibrationBankCall_level_le y x (keyCalibrationListState_valid A u z) h hh hc' H
  have hw := countedKeyCalibrationBankCall_work y x (keyCalibrationListState_valid A u z)
    (calibrationKeyPlannerLevel m h) h p H (exists_confidence_level hp.1 hp.2) s hR
  exact Nat.add_le_add_right (Nat.add_le_add_right hw ((n+1)^2)) 3

end ProphetSecretary.Statistics.Calibration
