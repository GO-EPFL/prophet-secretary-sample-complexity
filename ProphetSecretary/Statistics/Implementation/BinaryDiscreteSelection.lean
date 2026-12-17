import ProphetSecretary.Statistics.Implementation.CountedDiscreteSelection
import ProphetSecretary.Statistics.BinaryCalibrationPublic
import ProphetSecretary.Analysis.PolynomialWorkBound

/-!
# Binary target and categorical quantile selection

All numerical and category comparisons inspect counted binary words.
The selected categorical rank is the ceiling rank, and its lower policy
index is returned directly.
-/
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability
open CalibrationBinaryExpr
open scoped BigOperators

variable {N J m : ℕ} {TSeed : Type}

def countedBinaryFinLE (a b : Fin N) : Bool×ℕ :=
  let x := countedCalibrationNat a.val
  let y := countedCalibrationNat b.val
  let c := countedCalibrationLE x.1 y.1
  (c.1,x.2+y.2+c.2+3)

@[simp] lemma countedBinaryFinLE_value (a b : Fin N) :
    (countedBinaryFinLE a b).1=decide (a≤b) := by
  simp only [countedBinaryFinLE,countedCalibrationLE_value,countedCalibrationNat_value,Nat.cast_le]
  rfl

def binaryFinComparisonWork (B : ℕ) : ℕ :=
  2*(3*(B+1)+3)+calibrationComparisonWork B+3

lemma countedBinaryFinLE_work (a b : Fin N) (B : ℕ) (hN : N≤2^B) :
    (countedBinaryFinLE a b).2≤binaryFinComparisonWork B := by
  have ha : a.val≤2^B := a.isLt.le.trans hN
  have hb : b.val≤2^B := b.isLt.le.trans hN
  have hx := countedCalibrationNat_work a.val B ha
  have hy := countedCalibrationNat_work b.val B hb
  have hxh : RationalHeight (countedCalibrationNat a.val).1.value B := by
    rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ ha
  have hyh : RationalHeight (countedCalibrationNat b.val).1.value B := by
    rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hb
  have hc := countedCalibrationLE_work _ _ B hxh hyh
  change (countedCalibrationNat a.val).2+(countedCalibrationNat b.val).2+
    (countedCalibrationLE (countedCalibrationNat a.val).1 (countedCalibrationNat b.val).1).2+3≤
    2*(3*(B+1)+3)+calibrationComparisonWork B+3
  omega

def countedBinaryFinMinimum (a : Fin N) : List (Fin N×ℕ) → Fin N×ℕ
  | [] => (a,1)
  | b::l =>
    let c := countedBinaryFinLE a b.1
    let q := countedBinaryFinMinimum (if c.1 then a else b.1) l
    (q.1,b.2+c.2+q.2+3)

lemma countedBinaryFinMinimum_value (a : Fin N) (l : List (Fin N×ℕ)) :
    (countedBinaryFinMinimum a l).1=(l.map Prod.fst).foldl min a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    by_cases h : a≤b.1
    · simpa [countedBinaryFinMinimum,countedBinaryFinLE_value,h,min_eq_left h] using ih a
    · simpa [countedBinaryFinMinimum,countedBinaryFinLE_value,h,min_eq_right (le_of_not_ge h)] using ih b.1

lemma countedBinaryFinMinimum_work (a : Fin N) (l : List (Fin N×ℕ)) (B W : ℕ)
    (hN : N≤2^B) (hW : ∀ q∈l,q.2≤W) :
    (countedBinaryFinMinimum a l).2≤1+l.length*(W+binaryFinComparisonWork B+3) := by
  induction l generalizing a with
  | nil => simp [countedBinaryFinMinimum]
  | cons b l ih =>
    have hb := hW b List.mem_cons_self
    have hc := countedBinaryFinLE_work a b.1 B hN
    have ht := ih (if (countedBinaryFinLE a b.1).1 then a else b.1)
      (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [countedBinaryFinMinimum,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def countedBinaryDiscreteCategory (tau : Fin (J+1) → CalibrationBinary) (coin : CalibrationBinary) :
    Fin (J+2)×ℕ :=
  let vals := List.ofFn fun j : Fin (J+1) =>
    let c := countedCalibrationLE coin (tau j)
    (if c.1 then j.castSucc else Fin.last (J+1),c.2+4)
  let q := countedBinaryFinMinimum (Fin.last (J+1)) vals
  (q.1,q.2+2)

lemma countedBinaryDiscreteCategory_value (tau : Fin (J+1) → CalibrationBinary) (coin : CalibrationBinary) :
    (countedBinaryDiscreteCategory tau coin).1=
      (countedDiscreteCategory (fun j => (tau j).value) coin.value).1 := by
  simp only [countedBinaryDiscreteCategory,countedDiscreteCategory,countedBinaryFinMinimum_value,
    countedDiscreteMinimum_value,List.map_ofFn,Function.comp_def,countedCalibrationLE_value,decide_eq_true_eq]

def binaryDiscreteCategoryWork (J B : ℕ) : ℕ :=
  3+(J+1)*(calibrationComparisonWork B+binaryFinComparisonWork B+7)

lemma countedBinaryDiscreteCategory_work (tau : Fin (J+1) → CalibrationBinary) (coin : CalibrationBinary)
    (B : ℕ) (hJ : J+2≤2^B) (ht : ∀ j,RationalHeight (tau j).value B) (hc : RationalHeight coin.value B) :
    (countedBinaryDiscreteCategory tau coin).2≤binaryDiscreteCategoryWork J B := by
  have hh := countedBinaryFinMinimum_work (Fin.last (J+1))
    (List.ofFn fun j : Fin (J+1) =>
      (if (countedCalibrationLE coin (tau j)).1 then j.castSucc else Fin.last (J+1),
        (countedCalibrationLE coin (tau j)).2+4)) B (calibrationComparisonWork B+4) hJ (by
          intro q hq
          obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
          exact Nat.add_le_add_right (countedCalibrationLE_work _ _ B hc (ht j)) 4)
  simp only [List.length_ofFn] at hh
  change (countedBinaryFinMinimum (Fin.last (J+1))
    (List.ofFn fun j : Fin (J+1) =>
      (if (countedCalibrationLE coin (tau j)).1 then j.castSucc else Fin.last (J+1),
        (countedCalibrationLE coin (tau j)).2+4))).2+2≤_
  exact (Nat.add_le_add_right hh 2).trans_eq (by unfold binaryDiscreteCategoryWork; ring)

def countedBinaryFinInsert (a : Fin N) : List (Fin N) → List (Fin N)×ℕ
  | [] => ([a],1)
  | b::l =>
    let c := countedBinaryFinLE b a
    if c.1 then (a::b::l,c.2+4) else
      let q := countedBinaryFinInsert a l
      (b::q.1,c.2+q.2+4)

lemma countedBinaryFinInsert_value (a : Fin N) (l : List (Fin N)) :
    (countedBinaryFinInsert a l).1=List.orderedInsert (fun a b => b≤a) a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : b≤a <;> simp [countedBinaryFinInsert,countedBinaryFinLE_value,List.orderedInsert,h,ih]

lemma countedBinaryFinInsert_work (a : Fin N) (l : List (Fin N)) (B : ℕ) (hN : N≤2^B) :
    (countedBinaryFinInsert a l).2≤(l.length+1)*(binaryFinComparisonWork B+5) := by
  induction l with
  | nil => simp only [countedBinaryFinInsert,List.length_nil,zero_add,one_mul]; omega
  | cons b l ih =>
    have hc := countedBinaryFinLE_work b a B hN
    rw [countedBinaryFinInsert]
    dsimp only
    split_ifs
    · change (countedBinaryFinLE b a).2+4≤(l.length+1+1)*(binaryFinComparisonWork B+5)
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · change (countedBinaryFinLE b a).2+(countedBinaryFinInsert a l).2+4≤
        (l.length+1+1)*(binaryFinComparisonWork B+5)
      rw [Nat.add_mul,Nat.one_mul]
      omega

def countedBinaryFinSort : List (Fin N) → List (Fin N)×ℕ
  | [] => ([],1)
  | a::l =>
    let q := countedBinaryFinSort l
    let p := countedBinaryFinInsert a q.1
    (p.1,q.2+p.2+2)

lemma countedBinaryFinSort_value (l : List (Fin N)) :
    (countedBinaryFinSort l).1=List.insertionSort (fun a b => b≤a) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [countedBinaryFinSort,countedBinaryFinInsert_value,ih,List.insertionSort_cons]

lemma countedBinaryFinSort_length (l : List (Fin N)) : (countedBinaryFinSort l).1.length=l.length := by
  rw [countedBinaryFinSort_value,List.length_insertionSort]

lemma countedBinaryFinSort_work (l : List (Fin N)) (B : ℕ) (hN : N≤2^B) :
    (countedBinaryFinSort l).2≤2*(l.length+1)^2*(binaryFinComparisonWork B+5) := by
  let C := binaryFinComparisonWork B+5
  change (countedBinaryFinSort l).2≤2*(l.length+1)^2*C
  induction l with
  | nil => simp only [countedBinaryFinSort,List.length_nil,zero_add,one_pow,mul_one]; dsimp only [C]; omega
  | cons a l ih =>
    have hp := countedBinaryFinInsert_work a (countedBinaryFinSort l).1 B hN
    rw [countedBinaryFinSort_length] at hp
    change (countedBinaryFinInsert a (countedBinaryFinSort l).1).2≤(l.length+1)*C at hp
    change (countedBinaryFinSort l).2+(countedBinaryFinInsert a (countedBinaryFinSort l).1).2+2≤
      2*(l.length+1+1)^2*C
    have hC : 2≤C := by dsimp only [C]; omega
    calc
      _≤(2*(l.length+1)^2+(l.length+1)+1)*C := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
      _≤_ := Nat.mul_le_mul_right _ (by nlinarith)

def countedBinaryValidationRankScan (rho : CalibrationBinary) (j : ℕ) : ℕ → ℕ×ℕ
  | 0 => (j,1)
  | k+1 =>
    let a := countedCalibrationNat (j+1)
    let c := countedCalibrationLE rho a.1
    if c.1 then (j+1,a.2+c.2+4) else
      let q := countedBinaryValidationRankScan rho (j+1) k
      (q.1,q.2+a.2+c.2+4)

lemma countedBinaryValidationRankScan_value (rho : CalibrationBinary) (j k : ℕ) :
    (countedBinaryValidationRankScan rho j k).1=
      (countedKnotScan (fun i : ℕ => (i:ℚ)) rho.value j k).1 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    by_cases h : rho.value≤(j:ℚ)+1 <;>
      simp [countedBinaryValidationRankScan,countedKnotScan,h,ih]

def binaryValidationRankScanWork (B : ℕ) : ℕ :=
  3*(B+1)+3+calibrationComparisonWork B+4

lemma countedBinaryValidationRankScan_work (rho : CalibrationBinary) (j k M B : ℕ)
    (hM : M≤2^B) (hjk : j+k≤M) (hr : RationalHeight rho.value B) :
    (countedBinaryValidationRankScan rho j k).2≤1+k*binaryValidationRankScanWork B := by
  induction k generalizing j with
  | zero => simp [countedBinaryValidationRankScan]
  | succ k ih =>
    have hj : j+1≤2^B := (by omega : j+1≤M).trans hM
    have ha := countedCalibrationNat_work (j+1) B hj
    have hh : RationalHeight (countedCalibrationNat (j+1)).1.value B := by
      rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hj
    have hc := countedCalibrationLE_work rho _ B hr hh
    have ht := ih (j+1) (by omega)
    simp only [countedBinaryValidationRankScan,Nat.add_mul,Nat.one_mul]
    unfold binaryValidationRankScanWork at *
    split_ifs <;> omega

def countedBinaryValidationRank (m : ℕ) (rho : CalibrationBinary) : ℕ×ℕ :=
  let M := countedCalibrationNat m
  let a := BinaryRational.countedOperation .mul M.1 rho
  let r := countedBinaryValidationRankScan a.1 0 m
  (r.1,M.2+a.2+r.2+6)

lemma countedBinaryValidationRank_value (m : ℕ) (rho : CalibrationBinary) :
    (countedBinaryValidationRank m rho).1=(countedValidationRank m rho.value).1 := by
  simp only [countedBinaryValidationRank,countedValidationRank,countedBinaryValidationRankScan_value,
    countedCalibrationOp_value,rationalCalibrationOp,countedCalibrationNat_value]

def binaryValidationRankWork (m B : ℕ) : ℕ :=
  3*(B+1)+3+3600*(B+2)^3+1+m*binaryValidationRankScanWork (2*B+1)+6

lemma countedBinaryValidationRank_work (m : ℕ) (rho : CalibrationBinary) (B : ℕ)
    (hm : m≤2^B) (hr : RationalHeight rho.value B) :
    (countedBinaryValidationRank m rho).2≤binaryValidationRankWork m B := by
  have hM := countedCalibrationNat_work m B hm
  have hMh : RationalHeight (countedCalibrationNat m).1.value B := by
    rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hm
  have ha := BinaryRational.countedOperation_work .mul (countedCalibrationNat m).1 rho B hMh hr
  have hH : RationalHeight (BinaryRational.countedOperation .mul (countedCalibrationNat m).1 rho).1.value (2*B+1) := by
    rw [countedCalibrationOp_value]
    exact (hMh.mul hr).mono (by omega)
  have hScan := countedBinaryValidationRankScan_work _ 0 m m (2*B+1)
    (hm.trans (Nat.pow_le_pow_right (by decide) (by omega))) (by omega) hH
  change (countedCalibrationNat m).2+
    (BinaryRational.countedOperation .mul (countedCalibrationNat m).1 rho).2+
    (countedBinaryValidationRankScan (BinaryRational.countedOperation .mul (countedCalibrationNat m).1 rho).1 0 m).2+6≤_
  unfold binaryValidationRankWork
  omega

def countedBinaryDiscreteSelection (c : Fin m → Fin (J+2)) (rho : CalibrationBinary) : Fin (J+1)×ℕ :=
  if hm : 0<m then
    let rank := countedBinaryValidationRank m rho
    let k := validationDescendingPosition m rank.1 hm
    let sorted := countedBinaryFinSort (List.ofFn c)
    (validationPolicyIndex (sorted.1.get ⟨k.val,by rw [countedBinaryFinSort_length,List.length_ofFn]; exact k.isLt⟩),
      rank.2+sorted.2+12*(m+J+2))
  else (0,1)

lemma countedBinaryDiscreteSelection_value (c : Fin m → Fin (J+2)) (rho : CalibrationBinary) :
    (countedBinaryDiscreteSelection c rho).1=(countedDiscreteSelection c rho.value).1 := by
  unfold countedBinaryDiscreteSelection countedDiscreteSelection
  split_ifs with hm
  · dsimp only
    simp only [countedBinaryValidationRank_value]
    congr 1
    unfold countedOrderStatistic
    have he : (countedBinaryFinSort (List.ofFn c)).1=
        (countedInsertionSort (fun a b => b≤a) (List.ofFn c)).1 := by
      rw [countedBinaryFinSort_value,countedInsertionSort_value]
    have h := congrArg (fun l : List (Fin (J+2)) => l[(validationDescendingPosition m (countedValidationRank m rho.value).1 hm).val]?) he
    rw [List.getElem?_eq_getElem (by rw [countedBinaryFinSort_length,List.length_ofFn]; exact Fin.isLt _),
      List.getElem?_eq_getElem (by rw [countedInsertionSort_value,List.length_insertionSort,List.length_ofFn]; exact Fin.isLt _)] at h
    exact Option.some.inj h
  · rfl

def binaryDiscreteSelectionWork (m J B : ℕ) : ℕ :=
  binaryValidationRankWork m B+2*(m+1)^2*(binaryFinComparisonWork B+5)+12*(m+J+2)+1

lemma countedBinaryDiscreteSelection_work (c : Fin m → Fin (J+2)) (rho : CalibrationBinary) (B : ℕ)
    (hm : m≤2^B) (hJ : J+2≤2^B) (hr : RationalHeight rho.value B) :
    (countedBinaryDiscreteSelection c rho).2≤binaryDiscreteSelectionWork m J B := by
  unfold countedBinaryDiscreteSelection
  split_ifs with hm0
  · have hRank := countedBinaryValidationRank_work m rho B hm hr
    have hSort := countedBinaryFinSort_work (List.ofFn c) B hJ
    simp only [List.length_ofFn] at hSort
    dsimp only
    unfold binaryDiscreteSelectionWork
    omega
  · change 1≤_; unfold binaryDiscreteSelectionWork; omega

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
open CalibrationBinaryExpr
variable {J : ℕ} {TSeed : Type}

def countedBinaryDiscreteTarget (M : CalibrationBinary) (z : Fin (J+1) → CalibrationBinary) (m : ℕ)
    (estimate : CalibrationBinary → TSeed → CalibrationBinary×ℕ) (r : Fin (J+1) → TSeed) :
    CalibrationBinary×ℕ :=
  let a := countedCalibrationNat m
  let inv := BinaryRational.countedOperation .div 1 a.1
  let out := countedBinaryTargetScan M inv.1 (BinaryRational.ofRat (1/2)) (BinaryRational.ofRat (3/4))
    (List.ofFn fun j => (z j,estimate (z j) (r j)))
  (out.1,a.2+inv.2+out.2+32*(J+1)+32)

lemma countedBinaryDiscreteTarget_value (M : CalibrationBinary) (z : Fin (J+1) → CalibrationBinary) (m : ℕ)
    (estimate : CalibrationBinary → TSeed → CalibrationBinary×ℕ)
    (estimateQ : ℚ → TSeed → ℚ×ℕ)
    (he : ∀ z s,(estimate z s).1.value=(estimateQ z.value s).1) (r : Fin (J+1) → TSeed) :
    (countedBinaryDiscreteTarget M z m estimate r).1.value=
      (countedDiscreteTarget M.value (fun j => (z j).value) m estimateQ r).1 := by
  simp only [countedBinaryDiscreteTarget,countedBinaryTargetScan_value,countedCalibrationOp_value,
    rationalCalibrationOp,countedCalibrationNat_value,BinaryRational.one_value,BinaryRational.ofRat_value,
    countedDiscreteTarget,countedDiscreteMinimum_value,List.map_ofFn,Function.comp_def,he]

private lemma binaryTargetScan_height (M inv low high : CalibrationBinary)
    (calls : List (CalibrationBinary×(CalibrationBinary×ℕ))) (B : ℕ)
    (hM : RationalHeight M.value B) (hi : RationalHeight inv.value B)
    (hl : RationalHeight low.value B) (hh : RationalHeight high.value B)
    (hc : ∀ c∈calls,RationalHeight c.1.value B ∧ RationalHeight c.2.1.value B) :
    RationalHeight (countedBinaryTargetScan M inv low high calls).1.value (7*(B+1)) := by
  let A := 7*(B+1)
  have hBA : B≤A := by dsimp only [A]; omega
  let vals := calls.map fun c =>
    let q := (binaryTargetRatio M c.1 c.2.1 inv).evaluate
    (q.1,c.2.2+q.2+1)
  have hV : ∀ c∈vals,RationalHeight c.1.value A := by
    intro c hc'
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc'
    exact binaryTargetRatio_height M d.1 d.2.1 inv B hM (hc d hd).1 (hc d hd).2 hi
  have hMin := countedBinaryMinScan_height high vals A (hh.mono hBA) hV
  change RationalHeight (BinaryRational.countedOperation .maximum low (countedBinaryMinScan high vals).1).1.value A
  rw [countedCalibrationOp_value]
  simpa only [rationalCalibrationOp,max_self] using (hl.mono hBA).max hMin

def binaryDiscreteTargetWork (J B W : ℕ) : ℕ :=
  3*(B+1)+3+3600*(B+2)^3+binaryTargetScanWork (J+1) B W+32*(J+1)+32

lemma countedBinaryDiscreteTarget_bounds (M : CalibrationBinary) (z : Fin (J+1) → CalibrationBinary) (m : ℕ)
    (estimate : CalibrationBinary → TSeed → CalibrationBinary×ℕ) (r : Fin (J+1) → TSeed)
    (B W : ℕ) (hB : 2≤B) (hm : m≤2^B) (hM : RationalHeight M.value B)
    (hz : ∀ j,RationalHeight (z j).value B)
    (he : ∀ j,RationalHeight (estimate (z j) (r j)).1.value B ∧ (estimate (z j) (r j)).2≤W) :
    RationalHeight (countedBinaryDiscreteTarget M z m estimate r).1.value (7*(B+1)) ∧
      (countedBinaryDiscreteTarget M z m estimate r).2≤binaryDiscreteTargetWork J B W := by
  let a := countedCalibrationNat m
  let inv := BinaryRational.countedOperation .div 1 a.1
  let low := BinaryRational.ofRat (1/2)
  let high := BinaryRational.ofRat (3/4)
  let calls := List.ofFn fun j => (z j,estimate (z j) (r j))
  have ha : RationalHeight a.1.value B := by rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hm
  have hOne : RationalHeight (1:CalibrationBinary).value B := by
    rw [BinaryRational.one_value]; exact rationalHeight_one.mono (Nat.zero_le _)
  have hi : RationalHeight inv.1.value B := by
    simp only [inv,countedCalibrationOp_value,rationalCalibrationOp,BinaryRational.one_value]
    exact (rationalHeight_one.div ha).mono (by omega)
  have hl : RationalHeight low.value B := by
    rw [BinaryRational.ofRat_value]
    exact (show RationalHeight (1/2:ℚ) 2 by norm_num [RationalHeight]).mono hB
  have hh : RationalHeight high.value B := by
    rw [BinaryRational.ofRat_value]
    exact (show RationalHeight (3/4:ℚ) 2 by norm_num [RationalHeight]).mono hB
  have hCalls : ∀ c∈calls,RationalHeight c.1.value B ∧ RationalHeight c.2.1.value B ∧ c.2.2≤W := by
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨hz j,he j⟩
  refine ⟨binaryTargetScan_height M inv.1 low high calls B hM hi hl hh (fun c hc => ⟨(hCalls c hc).1,(hCalls c hc).2.1⟩),?_⟩
  have hA := countedCalibrationNat_work m B hm
  have hInv := BinaryRational.countedOperation_work .div 1 a.1 B hOne ha
  have hScan := countedBinaryTargetScan_work M inv.1 low high calls B W hM hi hl hh hCalls
  rw [List.length_ofFn] at hScan
  change a.2≤3*(B+1)+3 at hA
  change inv.2≤3600*(B+2)^3 at hInv
  change a.2+inv.2+(countedBinaryTargetScan M inv.1 low high calls).2+32*(J+1)+32≤_
  unfold binaryDiscreteTargetWork
  omega

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
variable {α : Type*} {N : α → ℕ}

private lemma binaryDiscreteAdd {F G : α → ℕ} [Fact (∀ x,0<N x)]
    (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :
    HasPolynomialWorkBound N (fun x => F x+G x) := HasPolynomialWorkBound.add Fact.out hF hG

local infixl:65 " +ₚ " => binaryDiscreteAdd
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

/-- The explicit binary budgets and target width compose polynomial bounds. -/
theorem binaryDiscreteSelectionBudgets_polynomial (hN : ∀ x,0<N x)
    {m J B W : α → ℕ} (hm : HasPolynomialWorkBound N m) (hJ : HasPolynomialWorkBound N J)
    (hB : HasPolynomialWorkBound N B) (hW : HasPolynomialWorkBound N W) :
    HasPolynomialWorkBound N (fun x => binaryDiscreteSelectionWork (m x) (J x) (B x)) ∧
    HasPolynomialWorkBound N (fun x => binaryDiscreteCategoryWork (J x) (B x)) ∧
    HasPolynomialWorkBound N (fun x => binaryDiscreteTargetWork (J x) (B x) (W x)) ∧
    HasPolynomialWorkBound N (fun x => 7*(B x+1)) := by
  letI : Fact (∀ x,0<N x) := ⟨hN⟩
  let c := HasPolynomialWorkBound.const N
  let op {F : α → ℕ} (hF : HasPolynomialWorkBound N F) := c 3600 *ₚ (hF +ₚ c 2) ^ₚ 3
  let cmp {F : α → ℕ} (hF : HasPolynomialWorkBound N F) := c 6800 *ₚ (hF +ₚ c 2) ^ₚ 3 +ₚ c 2
  let fin {F : α → ℕ} (hF : HasPolynomialWorkBound N F) :=
    c 2 *ₚ (c 3 *ₚ (hF +ₚ c 1) +ₚ c 3) +ₚ cmp hF +ₚ c 3
  let scan {F : α → ℕ} (hF : HasPolynomialWorkBound N F) :=
    c 3 *ₚ (hF +ₚ c 1) +ₚ c 3 +ₚ cmp hF +ₚ c 4
  let unit {F G : α → ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    op (hF *ₚ (hG +ₚ c 1)) +ₚ c 1
  have hRank : HasPolynomialWorkBound N (fun x => binaryValidationRankWork (m x) (B x)) :=
    c 3 *ₚ (hB +ₚ c 1) +ₚ c 3 +ₚ op hB +ₚ c 1 +ₚ hm *ₚ scan (c 2 *ₚ hB +ₚ c 1) +ₚ c 6
  have hSelection : HasPolynomialWorkBound N (fun x => binaryDiscreteSelectionWork (m x) (J x) (B x)) :=
    hRank +ₚ c 2 *ₚ (hm +ₚ c 1) ^ₚ 2 *ₚ (fin hB +ₚ c 5) +ₚ c 12 *ₚ (hm +ₚ hJ +ₚ c 2) +ₚ c 1
  have hCategory : HasPolynomialWorkBound N (fun x => binaryDiscreteCategoryWork (J x) (B x)) :=
    c 3 +ₚ (hJ +ₚ c 1) *ₚ (cmp hB +ₚ fin hB +ₚ c 7)
  have hA := c 7 *ₚ (hB +ₚ c 1)
  have hTargetScan : HasPolynomialWorkBound N (fun x => binaryTargetScanWork (J x+1) (B x) (W x)) :=
    c 2 +ₚ (hJ +ₚ c 1) *ₚ (hW +ₚ c 7 *ₚ unit (c 7) hB +ₚ c 1 +ₚ op hA +ₚ c 2) +ₚ op hA
  have hTarget : HasPolynomialWorkBound N (fun x => binaryDiscreteTargetWork (J x) (B x) (W x)) :=
    c 3 *ₚ (hB +ₚ c 1) +ₚ c 3 +ₚ op hB +ₚ hTargetScan +ₚ c 32 *ₚ (hJ +ₚ c 1) +ₚ c 32
  exact ⟨hSelection,hCategory,hTarget,hA⟩

end ProphetSecretary.Statistics.Calibration
