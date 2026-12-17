import ProphetSecretary.FixedHorizon.RuntimeRanks
import ProphetSecretary.FixedHorizon.RoundedGain

/-! # Public initialization and sample collection

The integer scale is computed with at most n+1 squared-integer tests.
Both levels and both confidence copy counts are found before querying
the empirical distributions. All sample slots are filled in row order.
-/

set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics ProphetSecretary.Probability ProphetSecretary.Analysis

def countedRoot (n : ℕ) : ℝ × ℕ :=
  ((((Finset.range (n+1)).filter (fun j => j*j ≤ n)).card : ℝ), 6*(n+1)+3)

lemma countedRoot_value (n : ℕ) : (countedRoot n).1 = root n := by
  have h : (Finset.range (n+1)).filter (fun j => j*j ≤ n) = Finset.range (Nat.sqrt n+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,←Nat.le_sqrt]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (Nat.sqrt_le_self n),h⟩⟩
  simp only [countedRoot,h,Finset.card_range,root,Nat.cast_add,Nat.cast_one]

structure Schedule where
  level : ℕ
  repeats : ℕ
  work : ℕ

def schedule (m : ℕ) [NeZero m] (h p : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    Schedule :=
  let r := countedSixSampleLevel (calibrationWeightBound m) h
    (sixSamplePrecision_exists calibrationWeightBound_ge_one hh)
  let c := countedConfidenceLevel p (exists_confidence_level hp.1 hp.2)
  ⟨r.1,2*c.1+1,r.2+c.2+100⟩

lemma schedule_value (m : ℕ) [NeZero m] (h p : ℝ) (hh : h ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    (schedule m h p hh hp).level = calibrationKeyPlannerLevel m h ∧
      (schedule m h p hh hp).repeats = copies p hp := by
  unfold schedule calibrationKeyPlannerLevel scalarKeyLevel
  rw [dif_pos (sixSamplePrecision_exists calibrationWeightBound_ge_one hh)]
  exact ⟨rfl,rfl⟩

lemma schedule_work (n m : ℕ) [NeZero m] (h p : ℝ) (hh : h ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    (schedule m h p hh hp).work ≤ queryBound n m h p hp + 109 := by
  have hr := countedSixSampleLevel_work (calibrationWeightBound m) h
    (sixSamplePrecision_exists calibrationWeightBound_ge_one hh)
  have hc := countedConfidenceLevel_work_le_copyCount p (exists_confidence_level hp.1 hp.2)
  have hl := (schedule_value m h p hh hp).1
  let B := copies p hp
  have hB : 2*B ≤ 10*(B+1)^2 := by nlinarith
  unfold queryBound keyCalibrationBankCallBound
  unfold schedule at hl ⊢
  dsimp only at hl ⊢
  unfold B copies at *
  omega

def sampleWork (n m : ℕ) := 3*m*n*(n+3)+2*n+3

/-- The scan can store all rows as it requests them. Only the current
counts are inspected before the next request. -/
lemma sampleWork_bound (n m : ℕ) (histories : Fin (3*m*n) → Transcript n) :
    (∑ a, (firstAvailableComparisons (3*m) (fun i => requests (histories a) i)
      (List.finRange n)+3))+2*n+3 ≤ sampleWork n m := by
  have h := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) =>
    Nat.add_le_add_right (firstAvailableRequest_comparisons_le (k:=3*m) (histories a)) 3)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

structure Parameters where
  grid : ℕ
  displacement : ℝ
  width : ℝ
  reduction : ℝ
  target : Schedule
  decisions : Schedule
  work : ℕ

def startup (n m : ℕ) [NeZero n] [NeZero m] (lo α M b : ℝ) (hl : lo ∈ Ioc (0:ℝ) (1/4))
    (hm : 2 ≤ m) (hJ : 0 < m*n) : Parameters :=
  let r := countedRoot n
  let t := schedule m _ _ (inverseSampleAccuracy_mem m hm) (pT m (m*n) hJ)
  let q := schedule m _ _ (discretePolicyAccuracy_mem m (NeZero.pos m)
    (half_pos hl.1) (by linarith only [hl.2])) (pP n m (m*n) hJ)
  ⟨m*n,α/r.1,8*M*r.1,b/n,t,q,r.2+t.work+q.work+(countedRealCountCutoff m).2+50*(n+m+2)⟩

lemma startup_value (n m : ℕ) [NeZero n] [NeZero m] (lo α M b : ℝ)
    (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < m*n) :
    let a := startup n m lo α M b hl hm hJ
    a.grid = m*n ∧ a.displacement = α/root n ∧ a.width = 8*M*root n ∧ a.reduction = b/n ∧
    a.target.level = calibrationKeyPlannerLevel m (1/(m:ℝ)) ∧
    a.target.repeats = copies _ (pT m (m*n) hJ) ∧
    a.decisions.level = calibrationKeyPlannerLevel m (discretePolicyAccuracy m (lo/2)) ∧
    a.decisions.repeats = copies _ (pP n m (m*n) hJ) := by
  dsimp only [startup]
  rw [countedRoot_value]
  exact ⟨rfl,rfl,rfl,rfl,(schedule_value _ _ _ _ _).1,(schedule_value _ _ _ _ _).2,
    schedule_value _ _ _ _ _⟩

def startupBound (n m : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < m*n) :=
  (6*(n+1)+3)+(targetBound n m (m*n) hJ+109)+(policyBound n m (m*n) lo hJ+109)+
    (12*m+9)+50*(n+m+2)

theorem startup_work (n m : ℕ) [NeZero n] [NeZero m] (lo α M b : ℝ)
    (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hm : 2 ≤ m) (hJ : 0 < m*n) :
    (startup n m lo α M b hl hm hJ).work ≤ startupBound n m lo hJ :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add le_rfl (schedule_work n m _ _ (inverseSampleAccuracy_mem m hm) (pT m (m*n) hJ)))
    (schedule_work n m _ _ (discretePolicyAccuracy_mem m (NeZero.pos m)
      (half_pos hl.1) (by linarith only [hl.2])) (pP n m (m*n) hJ))) (countedRealCountCutoff_work m)) _

end

end ProphetSecretary.FixedHorizon.Runtime
