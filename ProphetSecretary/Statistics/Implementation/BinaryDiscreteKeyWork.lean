import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyPreparation
import ProphetSecretary.Statistics.BinaryKeyWorkPolynomial

/-! # Explicit hard work bounds for independent-key discrete preparation -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m J : ℕ}

def binaryDiscreteKeyTargetHeight (T : FairCallSchedule) (n m Y M H : ℕ) : ℕ :=
  binaryKeyQueryValueHeight n m Y M 0 (9*(H+1)) T.bits T.level

def binaryDiscreteKeyWidth (T : FairCallSchedule) (n m J Y M H C : ℕ) : ℕ :=
  9*(H+1)+binaryDiscreteKeyTargetHeight T n m Y M H+
    binaryEmpiricalMaximumWidth n (n*m) Y M+(2*n+1)*(3*M+2)+C+J+m+4*Nat.clog 2 m+4

def binaryDiscreteKeyPolicyHeight (P : FairCallSchedule) (n m Y M H B : ℕ) : ℕ :=
  binaryKeyQueryValueHeight n m Y M (7*(B+1)) (9*(H+1)) P.bits P.level

noncomputable def binaryDiscreteKeyPrepareWork (T P : FairCallSchedule) (n m J Y M H C : ℕ) : ℕ :=
  let B := binaryDiscreteKeyWidth T n m J Y M H C
  let E := binaryDiscreteKeyPolicyHeight P n m Y M H B
  binaryDiscretePreparationWork n m J Y M H B E
    (binaryDiscreteKeyCallWork T n m Y M 0 (9*(H+1)))
    (binaryDiscreteKeyCallWork P n m Y M (7*(B+1)) (9*(H+1)))+6*(n+1)*(m+1)+5

lemma countedBinaryKeyDiscretePrepare_work (T P : FairCallSchedule) (lo hi : BinaryRational)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (r : DiscreteRankInput n m J BinaryRational (T.KeySeed n) (P.KeySeed n))
    (Y M H C : ℕ) (hY : ∀ i l,RationalHeight (y i l).value Y)
    (hm : m≤2^M) (hJ : J≤2^H) (hlo : RationalHeight lo.value H) (hhi : RationalHeight hi.value H)
    (hYC : Y≤C) (hTimes : ∀ l i,RationalHeight ((r.2.1 l).1.2 i).value C)
    (hCoins : ∀ l,RationalHeight ((r.2.1 l).2.2).value C) :
    (countedBinaryKeyDiscretePrepare T P lo hi y r).work≤binaryDiscreteKeyPrepareWork T P n m J Y M H C := by
  let q := discreteFirstBlock y
  let B := binaryDiscreteKeyWidth T n m J Y M H C
  let E := binaryDiscreteKeyPolicyHeight P n m Y M H B
  let profile := fun l : Fin m => ((r.2.1 l).1.1,discreteValidationBlock y l,(r.2.1 l).1.2,(r.2.1 l).2.1)
  have hq : ∀ i l,RationalHeight (q i l).value Y := by intro i l; exact hY _ _
  have hData : ∀ i l,RationalHeight (binaryDiscreteStoredInput q i l).value Y := by
    intro i l
    unfold binaryDiscreteStoredInput
    split_ifs
    · exact hq i l
    · rw [BinaryRational.zero_value]; exact rationalHeight_zero.mono (Nat.zero_le _)
  have hB : 2≤B := by dsimp [B,binaryDiscreteKeyWidth]; omega
  have hCoeff : 9*(H+1)≤B := by dsimp [B,binaryDiscreteKeyWidth]; omega
  have hC : C≤B := by dsimp [B,binaryDiscreteKeyWidth]; omega
  have hExp : B≤2^B := Nat.le_of_lt (Nat.lt_two_pow_self (n := B))
  have hTarget : ∀ z seed,RationalHeight z.value (9*(H+1)) →
      RationalHeight (countedBinaryDiscreteKeyCall T (binaryDiscreteStoredInput q) Finset.univ 1 z seed).1.value B ∧
      (countedBinaryDiscreteKeyCall T (binaryDiscreteStoredInput q) Finset.univ 1 z seed).2≤
        binaryDiscreteKeyCallWork T n m Y M 0 (9*(H+1)) := by
    intro z seed hz
    have hOne : RationalHeight (1:BinaryRational).value 0 := by rw [BinaryRational.one_value]; exact rationalHeight_one
    exact ⟨(countedBinaryDiscreteKeyCall_height T _ _ _ _ seed Y M 0 _ hm hData hOne hz (by omega)).mono
      (by dsimp [B,binaryDiscreteKeyWidth,binaryDiscreteKeyTargetHeight]; omega),
      countedBinaryDiscreteKeyCall_work T _ _ _ _ seed Y M 0 _ hm hData hOne hz (by omega)⟩
  have hEstimate : ∀ A u z seed,RationalHeight u.value (7*(B+1)) → RationalHeight z.value (9*(H+1)) →
      RationalHeight (countedBinaryDiscreteKeyCall P (binaryDiscreteStoredInput q) A u z seed).1.value E ∧
      (countedBinaryDiscreteKeyCall P (binaryDiscreteStoredInput q) A u z seed).2≤
        binaryDiscreteKeyCallWork P n m Y M (7*(B+1)) (9*(H+1)) := by
    intro A u z seed hu hz
    exact ⟨countedBinaryDiscreteKeyCall_height P _ A u z seed Y M _ _ hm hData hu hz (by omega),
      countedBinaryDiscreteKeyCall_work P _ A u z seed Y M _ _ hm hData hu hz (by omega)⟩
  have h := countedBinaryDiscretePreparation_bounds lo hi
    (fun a z seed => countedBinaryDiscreteKeyCall T a Finset.univ 1 z seed) (countedBinaryDiscreteKeyCall P)
    q r.1 profile (fun l => (r.2.1 l).2.2) Y M H B E _ _ hq hm hB
    ((by dsimp [B,binaryDiscreteKeyWidth]; omega : m≤B).trans hExp) hJ
    ((by dsimp [B,binaryDiscreteKeyWidth]; omega : J+2≤B).trans hExp)
    ((by dsimp [B,binaryDiscreteKeyWidth]; omega : 4*Nat.clog 2 m≤B).trans hExp)
    hlo hhi hCoeff (by dsimp [B,binaryDiscreteKeyWidth]; omega)
    (by dsimp [B,binaryDiscreteKeyWidth]; omega)
    (fun l i => (hY _ _).mono (hYC.trans hC))
    (fun l i => (hTimes l i).mono hC) (fun l => (hCoins l).mono hC) hTarget hEstimate
  rw [countedBinaryKeyDiscretePrepare_work_eq]
  unfold binaryDiscreteKeyPrepareWork
  exact Nat.add_le_add_right (Nat.add_le_add_right h.2.2.2 (6*(n+1)*(m+1))) 5

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability
variable {α : Type*} {N : α→ℕ}

private lemma discreteKeyWorkAdd {F G : α→ℕ} [Fact (∀ x,0<N x)]
    (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :
    HasPolynomialWorkBound N (fun x => F x+G x) := HasPolynomialWorkBound.add Fact.out hF hG
local infixl:65 " +ₚ " => discreteKeyWorkAdd
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

lemma binaryKeyQueryValueHeight_polynomial {n m Y M U Z b R : α→ℕ}
    (hN : ∀ x,0<N x) (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hY : HasPolynomialWorkBound N Y) (hM : HasPolynomialWorkBound N M)
    (hU : HasPolynomialWorkBound N U) (hZ : HasPolynomialWorkBound N Z)
    (hb : HasPolynomialWorkBound N b) (hExp : HasPolynomialWorkBound N (fun x => 13^R x)) :
    HasPolynomialWorkBound N (fun x => binaryKeyQueryValueHeight (n x) (m x) (Y x) (M x)
      (U x) (Z x) (b x) (R x)) := by
  letI : Fact (∀ x,0<N x) := ⟨hN⟩
  let c := HasPolynomialWorkBound.const N
  have hr : HasPolynomialWorkBound N R := hExp.of_le (fun x =>
    (Nat.lt_two_pow_self (n:=R x)).le.trans (Nat.pow_le_pow_left (by decide : 2≤13) _))
  have hW := hn *ₚ (c 2 *ₚ hM +ₚ c 3)
  have hPrimitive := hZ +ₚ hU +ₚ hr *ₚ hb +ₚ c 2 *ₚ hW +ₚ hm *ₚ (hY +ₚ c 1) +ₚ c 2 *ₚ hM +ₚ c 5
  exact hW +ₚ c 64 *ₚ (hPrimitive +ₚ c 1) *ₚ hExp +ₚ hU +ₚ hZ +ₚ c 3

lemma binaryDiscreteKeyCallWork_polynomial {s : α→FairCallSchedule} {n m Y M U Z : α→ℕ}
    (hN : ∀ x,0<N x) (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hY : HasPolynomialWorkBound N Y) (hM : HasPolynomialWorkBound N M)
    (hU : HasPolynomialWorkBound N U) (hZ : HasPolynomialWorkBound N Z)
    (hb : HasPolynomialWorkBound N (fun x => (s x).bits))
    (hCopies : HasPolynomialWorkBound N (fun x => confidenceCopyCount ((s x).failure:ℝ) (s x).realConfidence))
    (hExp : HasPolynomialWorkBound N (fun x => 13^(s x).level)) :
    HasPolynomialWorkBound N (fun x => binaryDiscreteKeyCallWork (s x) (n x) (m x) (Y x) (M x) (U x) (Z x)) := by
  letI : Fact (∀ x,0<N x) := ⟨hN⟩
  let c := HasPolynomialWorkBound.const N
  have ha : HasPolynomialWorkBound N (fun x => (countedConfidenceLevel (s x).failure (s x).confidence).1) :=
    hCopies.of_le (fun x => by
      rw [confidenceCopyCount_ratCast (s x).failure (s x).confidence (s x).realConfidence]
      unfold confidenceCopyCount
      omega)
  have hQuery := binaryKeyQueryWorkBound_polynomial hN hn hm hY hM hU hZ hb ha hExp
  have hClip : HasPolynomialWorkBound N (fun x => binaryCalibrationRowsWorkBound (n x) (m x) (Y x)) :=
    hn *ₚ hm *ₚ (c 2 *ₚ (c 3600 *ₚ (hY +ₚ c 2) ^ₚ 3) +ₚ c 2) +ₚ
      c 6 *ₚ hn *ₚ (hm +ₚ c 1) +ₚ c 2
  exact hQuery +ₚ hClip +ₚ c 1 +ₚ c 3 *ₚ hn +ₚ c 3

lemma binaryDiscreteKeyPrepareWork_polynomial {T P : α→FairCallSchedule} {n m J Y M H C : α→ℕ}
    (hN : ∀ x,0<N x) (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hJ : HasPolynomialWorkBound N J) (hY : HasPolynomialWorkBound N Y)
    (hM : HasPolynomialWorkBound N M) (hH : HasPolynomialWorkBound N H) (hC : HasPolynomialWorkBound N C)
    (hbT : HasPolynomialWorkBound N (fun x => (T x).bits))
    (hbP : HasPolynomialWorkBound N (fun x => (P x).bits))
    (hcT : HasPolynomialWorkBound N (fun x => confidenceCopyCount ((T x).failure:ℝ) (T x).realConfidence))
    (hcP : HasPolynomialWorkBound N (fun x => confidenceCopyCount ((P x).failure:ℝ) (P x).realConfidence))
    (heT : HasPolynomialWorkBound N (fun x => 13^(T x).level))
    (heP : HasPolynomialWorkBound N (fun x => 13^(P x).level)) :
    HasPolynomialWorkBound N (fun x => binaryDiscreteKeyPrepareWork (T x) (P x)
      (n x) (m x) (J x) (Y x) (M x) (H x) (C x)) := by
  letI : Fact (∀ x,0<N x) := ⟨hN⟩
  let c := HasPolynomialWorkBound.const N
  have hZ := c 9 *ₚ (hH +ₚ c 1)
  have hTgt := binaryKeyQueryValueHeight_polynomial hN hn hm hY hM (c 0) hZ hbT heT
  have hTrain : HasPolynomialWorkBound N (fun x => binaryEmpiricalMaximumWidth (n x) (n x*m x) (Y x) (M x)) :=
    hY +ₚ hM +ₚ c 4 *ₚ hM *ₚ hn +ₚ (hn *ₚ hm +ₚ c 2) *ₚ (hY +ₚ c 4 *ₚ hM *ₚ hn +ₚ c 2) +ₚ c 2
  have hLog := hm.of_le (fun x => clog_two_le_self (m x))
  have hB : HasPolynomialWorkBound N (fun x => binaryDiscreteKeyWidth (T x) (n x) (m x) (J x) (Y x) (M x) (H x) (C x)) :=
    hZ +ₚ hTgt +ₚ hTrain +ₚ (c 2 *ₚ hn +ₚ c 1) *ₚ (c 3 *ₚ hM +ₚ c 2) +ₚ hC +ₚ hJ +ₚ hm +ₚ c 4 *ₚ hLog +ₚ c 4
  have hU := c 7 *ₚ (hB +ₚ c 1)
  have hE := binaryKeyQueryValueHeight_polynomial hN hn hm hY hM hU hZ hbP heP
  have hWT := binaryDiscreteKeyCallWork_polynomial hN hn hm hY hM (c 0) hZ hbT hcT heT
  have hWP := binaryDiscreteKeyCallWork_polynomial hN hn hm hY hM hU hZ hbP hcP heP
  have hPrep := (binaryDiscretePreparationBudgets_polynomial hN hn hm hJ hY hM hH hB hE hWT hWP).1
  exact hPrep +ₚ c 6 *ₚ (hn +ₚ c 1) *ₚ (hm +ₚ c 1) +ₚ c 5

end ProphetSecretary.Statistics.Calibration
