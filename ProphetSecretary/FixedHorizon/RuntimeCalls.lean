import ProphetSecretary.FixedHorizon.RuntimeLearner
import ProphetSecretary.FixedHorizon.RuntimeDecision
import ProphetSecretary.Statistics.CalibrationWorkScales
import ProphetSecretary.Analysis.SixSampleSeedMap

/-! # Counted calls and the size of their random inputs -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics ProphetSecretary.Probability ProphetSecretary.Analysis

def copies (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :=
  confidenceCopyCount p (exists_confidence_level hp.1 hp.2)

def queryBound (n m : ℕ) (h p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :=
  keyCalibrationBankCallBound n m (calibrationKeyPlannerLevel m h) (copies p hp) + (n+1)^2 + 3

def bankDraws (n m : ℕ) (h p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (bank : CalibrationKeyPlannerSeed n m h p hp) :=
  ∑ l, ∑ k, 2*n*sixSampleTreeSeedCount l.val (bank l k)

def bankBound (n m : ℕ) (h p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :=
  let R := calibrationKeyPlannerLevel m h
  (R+1) * (copies p hp * (2*n*13^R))

theorem bankDraws_le (n m : ℕ) (h p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1)
    (bank : CalibrationKeyPlannerSeed n m h p hp) :
    bankDraws n m h p hp bank ≤ bankBound n m h p hp := by
  let R := calibrationKeyPlannerLevel m h
  have hx (l : Fin (R+1)) (k : Fin (copies p hp)) :
      2*n*sixSampleTreeSeedCount l.val (bank l k) ≤ 2*n*13^R :=
    Nat.mul_le_mul_left _ ((sixSampleTreeSeedCount_le _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ l.isLt)))
  have hsum := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
    Finset.sum_le_sum (fun k (_ : k∈Finset.univ) => hx l k))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  exact hsum

def call (n m : ℕ) (h p : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    Query n m (CalibrationKeyPlannerSeed n m h p hp) :=
  fun q A u z seed =>
    let v := countedRealKeyCalibrationCall h p hh hp q A u z seed
    (v.value,v.work)

lemma call_values (n m : ℕ) (h p : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    values (call n m h p hh hp) = calibrationKeyPlannerCall h p hp := by
  funext y A u z r
  exact countedRealKeyCalibrationCall_value h p hh hp y A u z r

lemma call_work [NeZero m] (h p : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (r : CalibrationKeyPlannerSeed n m h p hp) :
    (call n m h p hh hp (calibratedReservoir q) A u z r).2 ≤ queryBound n m h p hp :=
  countedRealKeyCalibrationCall_work h p hh hp _ ((calibratedReservoir_design_count q).trans
    (calibratedCountCutoff_le_targetCountCutoff m)) A u z r

variable [NeZero n] [NeZero m]

theorem pT (m J : ℕ) [NeZero m] (hJ : 0 < J) :
    discreteTargetFailureBudget m J ∈ Ioo (0:ℝ) 1 :=
  discreteTargetFailureBudget_mem m J (NeZero.pos m) hJ

theorem pP (n m J : ℕ) [NeZero n] [NeZero m] (hJ : 0 < J) :
    discretePolicyFailureBound n m J ∈ Ioo (0:ℝ) 1 :=
  discretePolicyFailureBudget_mem n m J (NeZero.pos n) (NeZero.pos m) hJ

def targetCall (n m J : ℕ) [NeZero m] (hm : 2 ≤ m) (hJ : 0 < J) :
    Reservoir n m → ℝ → TargetSeed n m J hJ → ℝ × ℕ :=
  fun q z r => call n m _ _ (inverseSampleAccuracy_mem m hm) (pT m J hJ) q Finset.univ 1 z r

def policyCall (n m J : ℕ) [NeZero n] [NeZero m]
    (lo : ℝ) (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hJ : 0 < J) :
    Query n m (PolicySeed n m J lo hJ) :=
  call n m _ _ (discretePolicyAccuracy_mem m (NeZero.pos m) (half_pos hl.1)
    (by linarith only [hl.2])) (pP n m J hJ)

def targetBound (n m J : ℕ) [NeZero m] (hJ : 0 < J) :=
  queryBound n m (1/(m:ℝ)) _ (pT m J hJ)

def policyBound (n m J : ℕ) [NeZero n] [NeZero m] (lo : ℝ) (hJ : 0 < J) :=
  queryBound n m (discretePolicyAccuracy m (lo/2)) _ (pP n m J hJ)

omit [NeZero n] in
lemma targetCall_value (hm : 2 ≤ m) (hJ : 0 < J) :
    (fun q z r => (targetCall n m J hm hJ q z r).1) = targetEstimate n m J hJ := by
  funext q z r
  exact countedRealKeyCalibrationCall_value _ _ (inverseSampleAccuracy_mem m hm)
    (pT m J hJ) q Finset.univ 1 z r

lemma policyCall_value {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hJ : 0 < J) :
    values (policyCall n m J lo hl hJ) = policyEstimate n m J lo hJ :=
  call_values _ _ _ _ _ _

omit [NeZero n] in
lemma targetCall_work (hm : 2 ≤ m) (hJ : 0 < J) (q : Reservoir n m) (z : ℝ) (r : TargetSeed n m J hJ) :
    (targetCall n m J hm hJ (calibratedReservoir q) z r).2 ≤ targetBound n m J hJ :=
  call_work _ _ (inverseSampleAccuracy_mem m hm) (pT m J hJ) q Finset.univ 1 z r

lemma policyCall_work {lo : ℝ} (hl : lo ∈ Ioc (0:ℝ) (1/4)) (hJ : 0 < J)
    (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (r : PolicySeed n m J lo hJ) :
    (policyCall n m J lo hl hJ (calibratedReservoir q) A u z r).2 ≤ policyBound n m J lo hJ :=
  call_work _ _ (discretePolicyAccuracy_mem m (NeZero.pos m) (half_pos hl.1)
    (by linarith only [hl.2])) (pP n m J hJ) q A u z r

end

end ProphetSecretary.FixedHorizon.Runtime
