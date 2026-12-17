import ProphetSecretary.Statistics.ScalarPlannerWorkData
import ProphetSecretary.Statistics.Implementation.CountedDiscreteSelection
import ProphetSecretary.Statistics.DiscreteRankValidation
import ProphetSecretary.Statistics.EmpiricalMaximumWork

/-! # Counted preparation of the discrete calibrated policy -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m J : ℕ} {TSeed PSeed K : Type} [Field K] [LinearOrder K]

def discreteStoredInput (cutoff : K) (q : Fin n → Fin m → K) : Fin n → Fin m → K :=
  let p := countedPlannerProbabilities (plannerStoredRows q)
  if (∑ i : Fin n,plannerProbabilityRead p.1 i)≤cutoff then q else fun _ _ => 0

structure CountedDiscretePreparation (K : Type) (n m J : ℕ) where
  rows : Fin n → Fin m → K
  selected : Fin (J+1)
  work : ℕ

def countedDiscretePreparation (lo hi cutoff : K)
    (target : (Fin n → Fin m → K) → K → TSeed → K × ℕ)
    (estimate : (Fin n → Fin m → K) → Finset (Fin n) → K → K → PSeed → K × ℕ)
    (q : Fin n → Fin m → K) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J K PSeed) (coin : Fin m → K) : CountedDiscretePreparation K n m J :=
  let p := countedPlannerProbabilities (plannerStoredRows q)
  let data := if (∑ i : Fin n,plannerProbabilityRead p.1 i)≤cutoff then q else fun _ _ => 0
  let M := countedEmpiricalMaximum (empiricalStoredRows data)
  let z := storedCalibrationCoefficient J lo hi
  let rho := countedDiscreteTarget M.1 (fun j : Fin (J+1) => z j.val) m (target data) rT
  let rows := Vector.ofFn fun l : Fin m =>
    let v := profile l
    countedRankValidationMemo z (estimate data) data false v.1 v.2.1 v.2.2.1 v.2.2.2
  let category := Vector.ofFn fun l : Fin m =>
    countedDiscreteCategory (fun j : Fin (J+1) => ((rows.get l).1[j.val]?).getD 1) (coin l)
  let select := countedDiscreteSelection (fun l => (category.get l).1) rho.1
  ⟨data,select.1,p.2+M.2+rho.2+(∑ l : Fin m, ((rows.get l).2+(category.get l).2+5))+select.2+
    8*(n+1)*(m+1)+4*(J+1)+10⟩

def discretePreparationWorkBound (n m J WT WP : ℕ) : ℕ :=
  20*(n+1)*(m+1)+100*(n+1)^2*(m+1)^2+(J+1)*(WT+11)+3+
    m*(n*(n*(m+2)+7+(J+1)*(WP+2))+(J+1)*(12*n+3)+7*(J+1)+8)+
    (8*(m+1)^2+4*m+7)+8*(n+1)*(m+1)+4*(J+1)+10

private lemma discretePrepGet {A : Type*} {c : ℕ} (f : Fin c → A) (i : Fin c) :
    (Vector.ofFn f).get i=f i := by simp [Vector.get]

lemma countedDiscretePreparation_work (lo hi cutoff : K)
    (target : (Fin n → Fin m → K) → K → TSeed → K × ℕ)
    (estimate : (Fin n → Fin m → K) → Finset (Fin n) → K → K → PSeed → K × ℕ)
    (q : Fin n → Fin m → K) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J K PSeed) (coin : Fin m → K) (WT WP : ℕ)
    (hT : ∀ z s,(target (discreteStoredInput cutoff q) z s).2≤WT)
    (hP : ∀ A u z s,(estimate (discreteStoredInput cutoff q) A u z s).2≤WP) :
    (countedDiscretePreparation lo hi cutoff target estimate q rT profile coin).work≤
      discretePreparationWorkBound n m J WT WP := by
  let data := discreteStoredInput cutoff q
  let z := storedCalibrationCoefficient J lo hi
  let M := countedEmpiricalMaximum (empiricalStoredRows data)
  let rho := countedDiscreteTarget M.1 (fun j : Fin (J+1) => z j.val) m (target data) rT
  let row := fun l : Fin m => let v := profile l
    countedRankValidationMemo z (estimate data) data false v.1 v.2.1 v.2.2.1 v.2.2.2
  let cat := fun l : Fin m => countedDiscreteCategory
    (fun j : Fin (J+1) => ((row l).1[j.val]?).getD 1) (coin l)
  have hp := countedPlannerProbabilities_work (plannerStoredRows q) m (fun _ => by simp)
  have hM := countedEmpiricalMaximum_work_le_rows data (fun _ => le_rfl)
  have ht := countedDiscreteTarget_work M.1 (fun j : Fin (J+1) => z j.val) m (target data) rT WT hT
  have hrow (l : Fin m) : (row l).2≤n*(n*(m+2)+7+(J+1)*(WP+2))+(J+1)*(12*n+3) :=
    countedRankValidationMemo_work_le z (estimate data) data false _ _ _ _ WP hP
  have hcat (l : Fin m) : (cat l).2≤7*(J+1)+3 := countedDiscreteCategory_work _ _
  have hsum := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
    Nat.add_le_add_right (Nat.add_le_add (hrow l) (hcat l)) 5)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  have hs := countedDiscreteSelection_work (fun l => (cat l).1) rho.1
  simp only [countedDiscretePreparation,discretePrepGet]
  change (countedPlannerProbabilities (plannerStoredRows q)).2+M.2+rho.2+
    (∑ l : Fin m, ((row l).2+(cat l).2+5))+(countedDiscreteSelection (fun l => (cat l).1) rho.1).2+
      8*(n+1)*(m+1)+4*(J+1)+10≤_
  dsimp only [discretePreparationWorkBound]
  have hEq : n*(n*(m+2)+7+(J+1)*(WP+2))+(J+1)*(12*n+3)+(7*(J+1)+3)+5=
      n*(n*(m+2)+7+(J+1)*(WP+2))+(J+1)*(12*n+3)+7*(J+1)+8 := by omega
  rw [hEq] at hsum
  dsimp only [M,rho] at *
  omega

lemma discreteStoredInput_value [NeZero m] (q : Reservoir n m) :
    discreteStoredInput (calibratedCountCutoff m) q=calibratedReservoir q := by
  have hCount : (∑ i : Fin n,plannerProbabilityRead (countedPlannerProbabilities (plannerStoredRows q)).1 i)=
      empiricalPositiveCount (reservoirCoordinates q) := by
    simp_rw [countedPlannerProbabilities_ofFn,empiricalPositiveProbability,positiveObservations]
    unfold empiricalPositiveCount
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_inv,mul_comm,←Finset.sum_boole]
    rfl
  simp only [discreteStoredInput,hCount,calibratedReservoir]

lemma countedDiscretePreparation_rows [NeZero m] (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ × ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (q : Reservoir n m) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J ℝ PSeed) (coin : Fin m → ℝ) :
    (countedDiscretePreparation lo hi (calibratedCountCutoff m) target estimate q rT profile coin).rows=
      calibratedReservoir q := discreteStoredInput_value q

lemma countedDiscretePreparation_selected [NeZero m] (lo hi : ℝ)
    (target : Reservoir n m → ℝ → TSeed → ℝ × ℕ)
    (estimate : Reservoir n m → Finset (Fin n) → ℝ → ℝ → PSeed → ℝ × ℕ)
    (q : Reservoir n m) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J ℝ PSeed) (coin : Fin m → ℝ)
    (τ : Fin m → Fin (J+1) → ℝ)
    (hDuration : ∀ l j,
      let a := calibratedReservoir q
      let v := profile l
      let out := countedRankValidationMemo (familyCoefficient lo hi J) (estimate a) a false v.1 v.2.1 v.2.2.1 v.2.2.2
      (out.1[j.val]?).getD 1=τ l j) :
    (countedDiscretePreparation lo hi (calibratedCountCutoff m) target estimate q rT profile coin).selected=
      discreteSelectedPolicyIndex (fun l => orderedDurationIndex (τ l) (coin l))
        (computedDiscreteTarget lo hi (fun a z s => (target a z s).1) q rT) := by
  let a := calibratedReservoir q
  let rho := computedDiscreteTarget lo hi (fun a z s => (target a z s).1) q rT
  have hM : (countedEmpiricalMaximum (empiricalStoredRows a)).1=(totalEmpiricalInstance a).expectedMaximum :=
    countedEmpiricalMaximum_eq_legacy (reservoirCoordinates a)
  have hTarget : (countedDiscreteTarget (countedEmpiricalMaximum (empiricalStoredRows a)).1
      (fun j : Fin (J+1) => storedCalibrationCoefficient J lo hi j.val) m (target a) rT).1=rho := by
    rw [countedDiscreteTarget_value,hM,storedCalibrationCoefficient_value]
    rfl
  have hRho : rho∈Ioc (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (computedDiscreteTarget_range lo hi _ q rT).1,
      (computedDiscreteTarget_range lo hi _ q rT).2.trans (by norm_num)⟩
  simp only [countedDiscretePreparation,discretePrepGet]
  change (countedDiscreteSelection _ _).1=_
  have hData := discreteStoredInput_value q
  simp only [discreteStoredInput] at hData
  rw [hData]
  rw [hTarget]
  simp_rw [storedCalibrationCoefficient_value,hDuration,countedDiscreteCategory_value]
  exact countedDiscreteSelection_value _ rho hRho

end ProphetSecretary.Statistics.Calibration
