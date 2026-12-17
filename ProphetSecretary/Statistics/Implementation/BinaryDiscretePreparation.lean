import ProphetSecretary.Statistics.Implementation.BinaryDiscreteSelection
import ProphetSecretary.Statistics.Implementation.BinaryRankProfiles
import ProphetSecretary.Statistics.BinaryCalibrationValidation
import ProphetSecretary.Statistics.Implementation.CountedDiscretePreparation

/-!
# Binary preparation of the discrete calibrated policy

The empirical count cutoff is exactly four ceiling binary logarithms.
Stored rows are the original rows or zero rows. Target and validation use
one shared coefficient table, and validation returns a categorical rank.
-/
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model
open CalibrationBinaryExpr
open scoped BigOperators
variable {n m J : ℕ} {TSeed PSeed : Type}

def countedBinaryDiscreteCutoff (m : ℕ) : CalibrationBinary×ℕ :=
  let q := countedCalibrationNat (4*(m-1).bits.length)
  (q.1,q.2+4*((m-1).bits.length+1)+4)

@[simp] lemma countedBinaryDiscreteCutoff_value (m : ℕ) :
    (countedBinaryDiscreteCutoff m).1.value=4*(Nat.clog 2 m:ℚ) := by
  simp only [countedBinaryDiscreteCutoff,countedCalibrationNat_value,calibrationClog_eq_width,Nat.cast_mul,Nat.cast_ofNat]

lemma countedBinaryDiscreteCutoff_bounds (m B : ℕ) (hm : m≤2^B)
    (hc : 4*Nat.clog 2 m≤2^B) :
    RationalHeight (countedBinaryDiscreteCutoff m).1.value B ∧
      (countedBinaryDiscreteCutoff m).2≤3*(B+1)+3+4*(B+2)+4 := by
  have hWord : 4*(m-1).bits.length≤2^B := by simpa only [calibrationClog_eq_width] using hc
  have hVal : RationalHeight (countedCalibrationNat (4*(m-1).bits.length)).1.value B := by
    rw [countedCalibrationNat_value]
    exact rationalHeight_natCast _ _ hWord
  have hW := countedCalibrationNat_work (4*(m-1).bits.length) B hWord
  have hLen : (m-1).bits.length≤B+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
    have hpow : 0<(2:ℕ)^B := by positivity
    omega
  exact ⟨hVal,by dsimp only [countedBinaryDiscreteCutoff]; omega⟩

def countedBinaryDiscreteCoefficients (J : ℕ) (lo hi : CalibrationBinary) :
    Vector CalibrationBinary (J+1)×ℕ :=
  let den := countedCalibrationNat J
  let calls : Vector (CalibrationBinary×ℕ) (J+1) := Vector.ofFn fun j =>
    let num := countedCalibrationNat j.val
    let q := (binaryFamilyCoefficientExpr lo hi num.1 den.1).evaluate
    (q.1,num.2+q.2+3)
  (calls.map Prod.fst,den.2+(∑ j : Fin (J+1),(calls.get j).2)+8*(J+1)+6)

def binaryDiscreteCoefficient (z : Vector CalibrationBinary (J+1)) (k : ℕ) : CalibrationBinary :=
  z.get (coefficientIndex J k)

@[simp] lemma countedBinaryDiscreteCoefficients_value (J : ℕ) (lo hi : CalibrationBinary) (k : ℕ) :
    (binaryDiscreteCoefficient (countedBinaryDiscreteCoefficients J lo hi).1 k).value=
      storedCalibrationCoefficient J lo.value hi.value k := by
  simp only [binaryDiscreteCoefficient,countedBinaryDiscreteCoefficients,calibrationVectorGet_map,
    calibrationVectorGet_ofFn,binaryFamilyCoefficientExpr_value,countedCalibrationNat_value,
    storedCalibrationCoefficient,coefficientIndex]

def binaryDiscreteCoefficientWork (J B : ℕ) : ℕ :=
  3*(B+1)+3+(J+1)*(3*(B+1)+3+9*workUnit 9 B+3)+8*(J+1)+6

lemma countedBinaryDiscreteCoefficients_bounds (J : ℕ) (lo hi : CalibrationBinary) (B : ℕ)
    (hJ : J≤2^B) (hlo : RationalHeight lo.value B) (hhi : RationalHeight hi.value B) :
    (∀ k,RationalHeight (binaryDiscreteCoefficient (countedBinaryDiscreteCoefficients J lo hi).1 k).value (9*(B+1))) ∧
      (countedBinaryDiscreteCoefficients J lo hi).2≤binaryDiscreteCoefficientWork J B := by
  let den := countedCalibrationNat J
  let calls : Vector (CalibrationBinary×ℕ) (J+1) := Vector.ofFn fun j =>
    let num := countedCalibrationNat j.val
    let q := (binaryFamilyCoefficientExpr lo hi num.1 den.1).evaluate
    (q.1,num.2+q.2+3)
  have hDen : RationalHeight den.1.value B := by rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hJ
  have hNum (j : Fin (J+1)) : RationalHeight (countedCalibrationNat j.val).1.value B := by
    rw [countedCalibrationNat_value]
    exact rationalHeight_natCast _ _ ((Nat.le_of_lt_succ j.isLt).trans hJ)
  have hW (j : Fin (J+1)) : (calls.get j).2≤3*(B+1)+3+9*workUnit 9 B+3 := by
    have hn := countedCalibrationNat_work j.val B ((Nat.le_of_lt_succ j.isLt).trans hJ)
    have he := binaryFamilyCoefficientExpr_work lo hi (countedCalibrationNat j.val).1 den.1 B hlo hhi (hNum j) hDen
    simp only [calls,calibrationVectorGet_ofFn]
    omega
  have hH (j : Fin (J+1)) : RationalHeight (calls.get j).1.value (9*(B+1)) := by
    simp only [calls,calibrationVectorGet_ofFn,binaryFamilyCoefficientExpr_value]
    exact (hlo.add (((hNum j).div hDen).mul (hhi.sub hlo))).mono (by omega)
  refine ⟨fun k => ?_,?_⟩
  · simpa only [binaryDiscreteCoefficient,countedBinaryDiscreteCoefficients,calibrationVectorGet_map] using hH (coefficientIndex J k)
  · have hd := countedCalibrationNat_work J B hJ
    have hs := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hW j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
    change den.2+(∑ j : Fin (J+1),(calls.get j).2)+8*(J+1)+6≤_
    unfold binaryDiscreteCoefficientWork
    change den.2≤3*(B+1)+3 at hd
    omega

def binaryDiscreteStoredInput (q : Fin n → Fin m → CalibrationBinary) : Fin n → Fin m → CalibrationBinary :=
  let raw := countedBinaryTrainingStatistics q
  let cutoff := countedBinaryDiscreteCutoff m
  if (countedCalibrationLE raw.positiveCount cutoff.1).1 then q else fun _ _ => 0

lemma binaryDiscreteStoredInput_value (q : Fin n → Fin m → CalibrationBinary) :
    (fun i l => (binaryDiscreteStoredInput q i l).value)=
      discreteStoredInput (4*(Nat.clog 2 m:ℚ)) (fun i l => (q i l).value) := by
  have h := (countedBinaryTrainingStatistics_value q).2.1
  simp only [binaryDiscreteStoredInput,countedCalibrationLE_value,countedBinaryDiscreteCutoff_value,h,
    discreteStoredInput,decide_eq_true_eq]
  split_ifs <;> simp only [BinaryRational.zero_value]

structure BinaryDiscretePreparation (n m J : ℕ) where
  rows : Fin n → Fin m → CalibrationBinary
  coefficients : Vector CalibrationBinary (J+1)
  active : Finset (Fin n)
  target : CalibrationBinary
  selected : Fin (J+1)
  work : ℕ

def countedBinaryDiscretePreparation (lo hi : CalibrationBinary)
    (target : (Fin n → Fin m → CalibrationBinary) → CalibrationBinary → TSeed → CalibrationBinary×ℕ)
    (estimate : (Fin n → Fin m → CalibrationBinary) → Finset (Fin n) → CalibrationBinary → CalibrationBinary → PSeed → CalibrationBinary×ℕ)
    (q : Fin n → Fin m → CalibrationBinary) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J CalibrationBinary PSeed) (coin : Fin m → CalibrationBinary) :
    BinaryDiscretePreparation n m J :=
  let raw := countedBinaryTrainingStatistics q
  let cutoff := countedBinaryDiscreteCutoff m
  let keep := countedCalibrationLE raw.positiveCount cutoff.1
  let data := if keep.1 then q else fun _ _ => 0
  let stats := countedBinaryTrainingStatistics data
  let coeff := countedBinaryDiscreteCoefficients J lo hi
  let z := binaryDiscreteCoefficient coeff.1
  let rho := countedBinaryDiscreteTarget stats.maximum (fun j : Fin (J+1) => z j.val) m (target data) rT
  let rows : Vector (Array CalibrationBinary×ℕ) m := Vector.ofFn fun l =>
    let p := profile l
    countedBinaryRankValidationMemo z (estimate data) stats.active false p.1 p.2.1 p.2.2.1 p.2.2.2
  let cats : Vector (Fin (J+2)×ℕ) m := Vector.ofFn fun l =>
    countedBinaryDiscreteCategory (fun j : Fin (J+1) => ((rows.get l).1[j.val]?).getD 1) (coin l)
  let out := countedBinaryDiscreteSelection (fun l => (cats.get l).1) rho.1
  ⟨data,coeff.1,stats.active,rho.1,out.1,raw.work+cutoff.2+keep.2+stats.work+coeff.2+rho.2+
    (∑ l : Fin m,((rows.get l).2+(cats.get l).2+6))+out.2+
      32*(n+1)*(m+1)+16*(J+1)+32⟩

lemma countedBinaryDiscretePreparation_rows (lo hi : CalibrationBinary)
    (target : (Fin n → Fin m → CalibrationBinary) → CalibrationBinary → TSeed → CalibrationBinary×ℕ)
    (estimate : (Fin n → Fin m → CalibrationBinary) → Finset (Fin n) → CalibrationBinary → CalibrationBinary → PSeed → CalibrationBinary×ℕ)
    (q : Fin n → Fin m → CalibrationBinary) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J CalibrationBinary PSeed) (coin : Fin m → CalibrationBinary) :
    (countedBinaryDiscretePreparation lo hi target estimate q rT profile coin).rows=binaryDiscreteStoredInput q := rfl

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model
open scoped BigOperators
variable {n m J : ℕ} {TSeed PSeed : Type}

private lemma binaryDiscreteRead_value (a : Array CalibrationBinary) (k : ℕ) :
    ((a[k]?).getD 1).value=((a.map BinaryRational.value)[k]?).getD 1 := by
  rw [Array.getElem?_map]
  cases a[k]? <;> simp

lemma countedBinaryDiscretePreparation_active (lo hi : CalibrationBinary)
    (target : (Fin n → Fin m → CalibrationBinary) → CalibrationBinary → TSeed → CalibrationBinary×ℕ)
    (estimate : (Fin n → Fin m → CalibrationBinary) → Finset (Fin n) → CalibrationBinary → CalibrationBinary → PSeed → CalibrationBinary×ℕ)
    (q : Fin n → Fin m → CalibrationBinary) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J CalibrationBinary PSeed) (coin : Fin m → CalibrationBinary) :
    (countedBinaryDiscretePreparation lo hi target estimate q rT profile coin).active=
      Finset.univ.filter (fun i : Fin n => (List.finRange m).any
        (fun l => decide (0<(binaryDiscreteStoredInput q i l).value))=true) :=
  (countedBinaryTrainingStatistics_value (binaryDiscreteStoredInput q)).2.2

/-- Exact rational semantics of the stored rows and the selected lower index. -/
theorem countedBinaryDiscretePreparation_value (lo hi : CalibrationBinary)
    (target : (Fin n → Fin m → CalibrationBinary) → CalibrationBinary → TSeed → CalibrationBinary×ℕ)
    (targetQ : (Fin n → Fin m → ℚ) → ℚ → TSeed → ℚ×ℕ)
    (hTarget : ∀ a z s,(target a z s).1.value=(targetQ (fun i l => (a i l).value) z.value s).1)
    (estimate : (Fin n → Fin m → CalibrationBinary) → Finset (Fin n) → CalibrationBinary → CalibrationBinary → PSeed → CalibrationBinary×ℕ)
    (estimateQ : (Fin n → Fin m → ℚ) → Finset (Fin n) → ℚ → ℚ → PSeed → ℚ×ℕ)
    (hEstimate : ∀ a A u z s,(estimate a A u z s).1.value=
      (estimateQ (fun i l => (a i l).value) A u.value z.value s).1)
    (q : Fin n → Fin m → CalibrationBinary) (rT : Fin (J+1) → TSeed)
    (profile : Fin m → CalibrationRankProfile n J CalibrationBinary PSeed) (coin : Fin m → CalibrationBinary) :
    let out := countedBinaryDiscretePreparation lo hi target estimate q rT profile coin
    let native := countedDiscretePreparation lo.value hi.value (4*(Nat.clog 2 m:ℚ)) targetQ estimateQ
      (fun i l => (q i l).value) rT (fun l => binaryCalibrationRankProfileValue (profile l)) (fun l => (coin l).value)
    (fun i l => (out.rows i l).value)=native.rows ∧ out.selected=native.selected := by
  let data := binaryDiscreteStoredInput q
  let dataQ := fun i l => (data i l).value
  let stats := countedBinaryTrainingStatistics data
  let coeff := countedBinaryDiscreteCoefficients J lo hi
  let z := binaryDiscreteCoefficient coeff.1
  let zQ := storedCalibrationCoefficient J lo.value hi.value
  let rho := countedBinaryDiscreteTarget stats.maximum (fun j : Fin (J+1) => z j.val) m (target data) rT
  let rhoQ := countedDiscreteTarget (countedEmpiricalMaximum (empiricalStoredRows dataQ)).1
    (fun j : Fin (J+1) => zQ j.val) m (targetQ dataQ) rT
  let row := fun l : Fin m => let p := profile l
    countedBinaryRankValidationMemo z (estimate data) stats.active false p.1 p.2.1 p.2.2.1 p.2.2.2
  let rowQ := fun l : Fin m => let p := binaryCalibrationRankProfileValue (profile l)
    countedRankValidationMemo zQ (estimateQ dataQ) dataQ false p.1 p.2.1 p.2.2.1 p.2.2.2
  let cat := fun l : Fin m => countedBinaryDiscreteCategory
    (fun j : Fin (J+1) => ((row l).1[j.val]?).getD 1) (coin l)
  let catQ := fun l : Fin m => countedDiscreteCategory
    (fun j : Fin (J+1) => ((rowQ l).1[j.val]?).getD 1) (coin l).value
  have hz : (fun k => (z k).value)=zQ := funext (countedBinaryDiscreteCoefficients_value J lo hi)
  have hStats := countedBinaryTrainingStatistics_value data
  have hRho : rho.1.value=rhoQ.1 := by
    have h := countedBinaryDiscreteTarget_value stats.maximum (fun j : Fin (J+1) => z j.val) m
      (target data) (targetQ dataQ) (hTarget data) rT
    rw [hStats.1] at h
    simp_rw [show ∀ k,(z k).value=zQ k from fun k => congrFun hz k] at h
    exact h
  have hRows (l : Fin m) : (row l).1.map BinaryRational.value=(rowQ l).1 := by
    have h := countedBinaryRankValidationMemo_value z (estimate data) (estimateQ dataQ)
      (hEstimate data) dataQ stats.active false (profile l).1 (profile l).2.1 (profile l).2.2.1
      (profile l).2.2.2 (fun k => binaryCalibrationActive_rank hStats.2.2 (profile l).1 k)
    rw [hz] at h
    exact h
  have hCats : (fun l => (cat l).1)=fun l => (catQ l).1 := by
    funext l
    rw [countedBinaryDiscreteCategory_value]
    simp_rw [binaryDiscreteRead_value,hRows l]
    rfl
  have hData : (if (∑ i : Fin n,plannerProbabilityRead
        (countedPlannerProbabilities (plannerStoredRows (fun i l => (q i l).value))).1 i)≤4*(Nat.clog 2 m:ℚ)
      then (fun i l => (q i l).value) else fun _ _ => 0)=dataQ := by
    simpa only [discreteStoredInput] using (binaryDiscreteStoredInput_value q).symm
  constructor
  · change dataQ=discreteStoredInput _ _
    exact binaryDiscreteStoredInput_value q
  · dsimp only [countedBinaryDiscretePreparation,countedDiscretePreparation]
    simp only [calibrationVectorGet_ofFn]
    rw [hData]
    change (countedBinaryDiscreteSelection (fun l => (cat l).1) rho.1).1=
      (countedDiscreteSelection (fun l => (catQ l).1) rhoQ.1).1
    rw [countedBinaryDiscreteSelection_value,hRho,hCats]

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
open CalibrationBinaryExpr
open scoped BigOperators
variable {n m J : ℕ} {TSeed PSeed : Type}

private lemma discreteDurationScan_height {a : Type} (test : a→Bool×ℕ)
    (clock : a→CalibrationBinary) (l : List a) (B : ℕ)
    (h : ∀ k,RationalHeight (clock k).value B) :
    RationalHeight (countedBinaryDurationScan test clock l).1.value B := by
  induction l with
  | nil =>
    change RationalHeight (1:CalibrationBinary).value B
    rw [BinaryRational.one_value]
    exact rationalHeight_one.mono (Nat.zero_le _)
  | cons a l ih =>
    rw [countedBinaryDurationScan]
    dsimp only
    split_ifs
    · exact h a
    · exact ih

private lemma discreteValidation_duration_height (z : ℕ→CalibrationBinary)
    (estimate : Finset (Fin n)→CalibrationBinary→CalibrationBinary→PSeed→CalibrationBinary×ℕ)
    (active : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (x s : Fin n→CalibrationBinary)
    (r : PolicyQueryArray n J PSeed) (j B : ℕ) (hs : ∀ k,RationalHeight (s k).value B) :
    RationalHeight (((countedBinaryRankValidationMemo z estimate active false p x s r).1[j]?).getD 1 :
      CalibrationBinary).value B := by
  unfold countedBinaryRankValidationMemo
  dsimp only
  rw [Array.map_ofFn]
  by_cases hj : j<J+1
  · rw [Array.getElem?_ofFn,dif_pos hj,Option.getD_some]
    exact discreteDurationScan_height _ _ _ B hs
  · rw [Array.getElem?_ofFn,dif_neg hj,Option.getD_none,BinaryRational.one_value]
    exact rationalHeight_one.mono (Nat.zero_le _)

def binaryDiscretePreparationWork (n m J Y P H B E WT WP : ℕ) : ℕ :=
  2*binaryTrainingStatisticsWork n m Y P+
    (3*(B+1)+3+4*(B+2)+4)+calibrationComparisonWork B+
    binaryDiscreteCoefficientWork J H+binaryDiscreteTargetWork J B WT+
    m*(binaryCalibrationValidationWork n J (B+E) E WP+binaryDiscreteCategoryWork J B+6)+
    binaryDiscreteSelectionWork m J (7*(B+1))+32*(n+1)*(m+1)+16*(J+1)+32

/-- Bit work and output widths of the actual preparation algorithm, in terms of
its counted target and continuation-value query algorithms. -/
theorem countedBinaryDiscretePreparation_bounds (lo hi : CalibrationBinary)
    (target : (Fin n→Fin m→CalibrationBinary)→CalibrationBinary→TSeed→CalibrationBinary×ℕ)
    (estimate : (Fin n→Fin m→CalibrationBinary)→Finset (Fin n)→CalibrationBinary→CalibrationBinary→PSeed→CalibrationBinary×ℕ)
    (q : Fin n→Fin m→CalibrationBinary) (rT : Fin (J+1)→TSeed)
    (profile : Fin m→CalibrationRankProfile n J CalibrationBinary PSeed) (coin : Fin m→CalibrationBinary)
    (Y P H B E WT WP : ℕ)
    (hY : ∀ i l,RationalHeight (q i l).value Y) (hP : m≤2^P)
    (hB : 2≤B) (hm : m≤2^B) (hJ : J≤2^H) (hCat : J+2≤2^B)
    (hCut : 4*Nat.clog 2 m≤2^B)
    (hlo : RationalHeight lo.value H) (hhi : RationalHeight hi.value H)
    (hCoeff : 9*(H+1)≤B) (hMax : binaryEmpiricalMaximumWidth n (n*m) Y P≤B)
    (hCount : (2*n+1)*(3*P+2)≤B)
    (hValues : ∀ l i,RationalHeight ((profile l).2.1 i).value B)
    (hTimes : ∀ l i,RationalHeight ((profile l).2.2.1 i).value B)
    (hCoins : ∀ l,RationalHeight (coin l).value B)
    (hTarget : ∀ z s,RationalHeight z.value (9*(H+1)) →
      let a := target (binaryDiscreteStoredInput q) z s
      RationalHeight a.1.value B ∧ a.2≤WT)
    (hEstimate : ∀ A u z s,RationalHeight u.value (7*(B+1)) →
      RationalHeight z.value (9*(H+1)) →
      let a := estimate (binaryDiscreteStoredInput q) A u z s
      RationalHeight a.1.value E ∧ a.2≤WP) :
    let out := countedBinaryDiscretePreparation lo hi target estimate q rT profile coin
    (∀ i l,RationalHeight (out.rows i l).value Y) ∧
    (∀ k,RationalHeight (binaryDiscreteCoefficient out.coefficients k).value (9*(H+1))) ∧
    RationalHeight out.target.value (7*(B+1)) ∧
    out.work≤binaryDiscretePreparationWork n m J Y P H B E WT WP := by
  let data := binaryDiscreteStoredInput q
  let raw := countedBinaryTrainingStatistics q
  let stats := countedBinaryTrainingStatistics data
  let cutoff := countedBinaryDiscreteCutoff m
  let keep := countedCalibrationLE raw.positiveCount cutoff.1
  let coeff := countedBinaryDiscreteCoefficients J lo hi
  let z := binaryDiscreteCoefficient coeff.1
  let rho := countedBinaryDiscreteTarget stats.maximum (fun j : Fin (J+1) => z j.val) m (target data) rT
  let row := fun l : Fin m => let p := profile l
    countedBinaryRankValidationMemo z (estimate data) stats.active false p.1 p.2.1 p.2.2.1 p.2.2.2
  let cat := fun l : Fin m => countedBinaryDiscreteCategory
    (fun j : Fin (J+1) => ((row l).1[j.val]?).getD 1) (coin l)
  let out := countedBinaryDiscreteSelection (fun l => (cat l).1) rho.1
  have hData : ∀ i l,RationalHeight (data i l).value Y := by
    intro i l
    dsimp only [data,binaryDiscreteStoredInput]
    split_ifs
    · exact hY i l
    · rw [BinaryRational.zero_value]
      exact rationalHeight_zero.mono (Nat.zero_le _)
  have hRaw := countedBinaryTrainingStatistics_work q Y P hY hP
  have hStats := countedBinaryTrainingStatistics_work data Y P hData hP
  have hRawHeight := countedBinaryTrainingStatistics_height q Y P hY hP
  have hStatsHeight := countedBinaryTrainingStatistics_height data Y P hData hP
  have hCutoff := countedBinaryDiscreteCutoff_bounds m B hm hCut
  have hKeep := countedCalibrationLE_work raw.positiveCount cutoff.1 B
    (hRawHeight.2.mono hCount) hCutoff.1
  have hCoefficients := countedBinaryDiscreteCoefficients_bounds J lo hi H hJ hlo hhi
  have hz : ∀ k,RationalHeight (z k).value (9*(H+1)) := hCoefficients.1
  have hRho := countedBinaryDiscreteTarget_bounds stats.maximum (fun j : Fin (J+1) => z j.val) m
    (target data) rT B WT hB hm (hStatsHeight.1.mono hMax)
    (fun j => (hz j.val).mono hCoeff) (fun j => hTarget _ _ (hz j.val))
  have hRows (l : Fin m) : (row l).2≤binaryCalibrationValidationWork n J (B+E) E WP := by
    let p := profile l
    refine countedBinaryRankValidationMemo_work z (estimate data) stats.active false
      p.1 p.2.1 p.2.2.1 p.2.2.2 (B+E) E WP
      (fun j => (hz j.val).mono (hCoeff.trans (by omega)))
      (fun k => (hTimes l k).mono (by omega))
      (fun k => (hValues l k).mono (by omega)) (by omega) ?_
    intro k j _
    apply hEstimate _ _ _ _
    · rw [CalibrationBinaryExpr.evaluate_value]
      exact (binaryRemainingHorizon (p.2.2.1 k)).value_height B
        (binaryRemainingHorizon_leaves _ _ (hTimes l k))
    · exact hz j
  have hRowHeight (l : Fin m) (j : Fin (J+1)) :
      RationalHeight (((row l).1[j.val]?).getD 1 : CalibrationBinary).value B :=
    discreteValidation_duration_height z (estimate data) stats.active (profile l).1
      (profile l).2.1 (profile l).2.2.1 (profile l).2.2.2 j.val B (hTimes l)
  have hCats (l : Fin m) : (cat l).2≤binaryDiscreteCategoryWork J B :=
    countedBinaryDiscreteCategory_work _ _ B hCat (hRowHeight l) (hCoins l)
  have hSum : (∑ l : Fin m,((row l).2+(cat l).2+6))≤
      m*(binaryCalibrationValidationWork n J (B+E) E WP+binaryDiscreteCategoryWork J B+6) := by
    have hh := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
      Nat.add_le_add_right (Nat.add_le_add (hRows l) (hCats l)) 6)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using hh
  have hBA : B≤7*(B+1) := by omega
  have hPow : (2:ℕ)^B≤2^(7*(B+1)) := Nat.pow_le_pow_right (by omega) hBA
  have hOut := countedBinaryDiscreteSelection_work (fun l => (cat l).1) rho.1 (7*(B+1))
    (hm.trans hPow) (hCat.trans hPow) hRho.1
  refine ⟨hData,hz,hRho.1,?_⟩
  dsimp only [countedBinaryDiscretePreparation]
  simp only [calibrationVectorGet_ofFn]
  change raw.work+cutoff.2+keep.2+stats.work+coeff.2+rho.2+
    (∑ l : Fin m,((row l).2+(cat l).2+6))+out.2+
      32*(n+1)*(m+1)+16*(J+1)+32≤_
  change raw.work≤_ at hRaw
  change stats.work≤_ at hStats
  have hCutoffWork := hCutoff.2
  change cutoff.2≤_ at hCutoffWork
  change keep.2≤_ at hKeep
  have hCoefficientWork := hCoefficients.2
  change coeff.2≤_ at hCoefficientWork
  have hRhoWork := hRho.2
  change rho.2≤_ at hRhoWork
  change out.2≤_ at hOut
  unfold binaryDiscretePreparationWork
  omega

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
variable {α : Type*} {N : α→ℕ}

private lemma preparationAdd {F G : α→ℕ} [Fact (∀ x,0<N x)]
    (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :
    HasPolynomialWorkBound N (fun x => F x+G x) := HasPolynomialWorkBound.add Fact.out hF hG
local infixl:65 " +ₚ " => preparationAdd
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

/-- Polynomial public dimensions, operand widths and query bounds give a
polynomial bit bound for the discrete preparation algorithm. -/
theorem binaryDiscretePreparationBudgets_polynomial (hN : ∀ x,0<N x)
    {n m J Y P H B E WT WP : α→ℕ}
    (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hJ : HasPolynomialWorkBound N J) (hY : HasPolynomialWorkBound N Y)
    (hP : HasPolynomialWorkBound N P) (hH : HasPolynomialWorkBound N H)
    (hB : HasPolynomialWorkBound N B) (hE : HasPolynomialWorkBound N E)
    (hWT : HasPolynomialWorkBound N WT) (hWP : HasPolynomialWorkBound N WP) :
    HasPolynomialWorkBound N (fun x => binaryDiscretePreparationWork
      (n x) (m x) (J x) (Y x) (P x) (H x) (B x) (E x) (WT x) (WP x)) ∧
    HasPolynomialWorkBound N (fun x => 9*(H x+1)) ∧
    HasPolynomialWorkBound N (fun x => 7*(B x+1)) := by
  letI : Fact (∀ x,0<N x) := ⟨hN⟩
  let c := HasPolynomialWorkBound.const N
  let op {F : α→ℕ} (hF : HasPolynomialWorkBound N F) := c 3600 *ₚ (hF +ₚ c 2) ^ₚ 3
  let cmp {F : α→ℕ} (hF : HasPolynomialWorkBound N F) := c 6800 *ₚ (hF +ₚ c 2) ^ₚ 3 +ₚ c 2
  let field {F : α→ℕ} (hF : HasPolynomialWorkBound N F) := cmp hF +ₚ op hF +ₚ c 4
  let unit {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    op (hF *ₚ (hG +ₚ c 1)) +ₚ c 1
  have hNM := hn *ₚ hm
  have hTrainWidth : HasPolynomialWorkBound N (fun x => binaryEmpiricalMaximumWidth (n x) (n x*m x) (Y x) (P x)) :=
    hY +ₚ hP +ₚ c 4 *ₚ hP *ₚ hn +ₚ (hNM +ₚ c 2) *ₚ (hY +ₚ c 4 *ₚ hP *ₚ hn +ₚ c 2) +ₚ c 2
  have hMaximum : HasPolynomialWorkBound N (fun x => binaryEmpiricalMaximumWork (n x) (n x*m x) (Y x) (P x)) :=
    c 1 +ₚ c 2 *ₚ hn +ₚ c 2 *ₚ hNM +ₚ (c 1 +ₚ hNM *ₚ (cmp hTrainWidth +ₚ c 2)) +ₚ
      (hNM +ₚ c 2) ^ₚ 2 *ₚ (cmp hTrainWidth +ₚ c 4) +ₚ c 2 +ₚ
      (c 1 +ₚ (hNM +ₚ c 1) *ₚ (c 16 *ₚ (hn +ₚ hNM +ₚ c 1) +ₚ c 8) *ₚ field hTrainWidth) +ₚ c 1
  have hStats : HasPolynomialWorkBound N (fun x => binaryTrainingStatisticsWork (n x) (m x) (Y x) (P x)) :=
    hMaximum +ₚ (c 2 *ₚ hn +ₚ c 1) *ₚ unit (c 2 *ₚ hn +ₚ c 1) (c 3 *ₚ hP +ₚ c 1) +ₚ
      hn *ₚ ((hm +ₚ c 1) *ₚ c 12 *ₚ field (c 2 *ₚ (hY +ₚ hP) +ₚ c 1) +ₚ c 2) +ₚ
      hn *ₚ (cmp (c 3 *ₚ hP +ₚ c 1) +ₚ c 2) +ₚ c 6 *ₚ (hn +ₚ c 1) *ₚ (hm +ₚ c 1)
  have hCoeff : HasPolynomialWorkBound N (fun x => binaryDiscreteCoefficientWork (J x) (H x)) :=
    c 3 *ₚ (hH +ₚ c 1) +ₚ c 3 +ₚ (hJ +ₚ c 1) *ₚ
      (c 3 *ₚ (hH +ₚ c 1) +ₚ c 3 +ₚ c 9 *ₚ unit (c 9) hH +ₚ c 3) +ₚ c 8 *ₚ (hJ +ₚ c 1) +ₚ c 6
  have hBE := hB +ₚ hE
  have hAccept : HasPolynomialWorkBound N (fun x => binaryRankAcceptWork (B x+E x)) :=
    c 3 *ₚ cmp (c 11 *ₚ (hBE +ₚ c 1)) +ₚ c 11 *ₚ unit (c 11) hBE +ₚ c 5
  have hValidation : HasPolynomialWorkBound N (fun x => binaryCalibrationValidationWork (n x) (J x) (B x+E x) (E x) (WP x)) :=
    hn *ₚ (hn +ₚ c 7 *ₚ unit (c 7) hBE +ₚ (hJ +ₚ c 1) *ₚ (hWP +ₚ op hE +ₚ c 3) +ₚ c 6) +ₚ
      (hJ +ₚ c 1) *ₚ (c 3 +ₚ hn *ₚ (hAccept +ₚ c 2)) +ₚ c 2
  have hStages := binaryDiscreteSelectionBudgets_polynomial hN hm hJ hB hWT
  have hA := hStages.2.2.2
  have hSelect := (binaryDiscreteSelectionBudgets_polynomial hN hm hJ hA hWT).1
  exact ⟨c 2 *ₚ hStats +ₚ (c 3 *ₚ (hB +ₚ c 1) +ₚ c 3 +ₚ c 4 *ₚ (hB +ₚ c 2) +ₚ c 4) +ₚ
      cmp hB +ₚ hCoeff +ₚ hStages.2.2.1 +ₚ hm *ₚ (hValidation +ₚ hStages.2.1 +ₚ c 6) +ₚ
      hSelect +ₚ c 32 *ₚ (hn +ₚ c 1) *ₚ (hm +ₚ c 1) +ₚ c 16 *ₚ (hJ +ₚ c 1) +ₚ c 32,
    c 9 *ₚ (hH +ₚ c 1),hA⟩

end ProphetSecretary.Statistics.Calibration
