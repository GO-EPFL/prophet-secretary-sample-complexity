import ProphetSecretary.Statistics.Implementation.BinaryExpressionPowers
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteClockScale
import ProphetSecretary.Statistics.BinaryKeyPublicSchedule
import ProphetSecretary.Statistics.BinaryPublicGrid
import ProphetSecretary.Statistics.Implementation.DiscreteExecutionParameters

/-!
# Measured public inputs for the discrete learner

The target and policy queries use the shared coefficient grid and the exact
four-logarithm count cutoff. Their tolerances and failure budgets are computed
by counted binary arithmetic before the independent query tapes are drawn.
-/

open scoped BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
open CalibrationBinaryExpr

def binaryDiscreteInputExpr (n m J count zlo : BinaryRational) (i : Fin 5) : CalibrationBinaryExpr :=
  let x := CalibrationBinaryExpr.atom m
  let t := CalibrationBinaryExpr.atom (BinaryRational.ofRat 2)
  let u := CalibrationBinaryExpr.atom 1
  let mm : CalibrationBinaryExpr := .node .mul x x
  let cl : CalibrationBinaryExpr := .node .add u (.atom count)
  match i.val with
  | 0 => .node .mul (.atom (BinaryRational.ofRat ((4 : ℚ)^8))) (repeatedProduct (.node .mul t x) 32)
  | 1 => .node .div u x
  | 2 => .node .div u (.node .mul mm (.node .add (.atom J) u))
  | 3 => .node .div (.atom zlo) (.node .mul x (.node .mul cl cl))
  | _ => .node .div u (.node .mul (.node .mul mm (.atom n)) (.node .add (.atom J) u))

def countedBinaryDiscretePublicInputs (n m J : ℕ) (zlo : BinaryRational) :
    (Fin 5 → BinaryRational) × ℕ :=
  let N := countedCalibrationNat n
  let M := countedCalibrationNat m
  let K := countedCalibrationNat J
  let R := countedCalibrationNat (4*(m-1).bits.length)
  let q := Vector.ofFn fun i => (binaryDiscreteInputExpr N.1 M.1 K.1 R.1 zlo i).evaluate
  (fun i => (q.get i).1,N.2+M.2+K.2+R.2+4*(m-1).bits.length+
    (∑ i : Fin 5, ((q.get i).2+2))+10)

private lemma discreteInputs_get_ofFn {A : Type*} {N : ℕ} (f : Fin N → A) (i : Fin N) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

theorem countedBinaryDiscretePublicInputs_value (n m J : ℕ) (zlo : BinaryRational) :
    let x := (countedBinaryDiscretePublicInputs n m J zlo).1
    (x 0).value=rationalCalibrationWeightBound m ∧
      (x 1).value=1/(m:ℚ) ∧
      (x 2).value=1/((m:ℚ)^2*(J+1)) ∧
      (x 3).value=zlo.value/((m:ℚ)*(1+4*(Nat.clog 2 m:ℚ))^2) ∧
      (x 4).value=1/((m:ℚ)^2*n*(J+1)) := by
  norm_num [countedBinaryDiscretePublicInputs,discreteInputs_get_ofFn,evaluate_value,binaryDiscreteInputExpr,
    value,rationalCalibrationOp,←calibrationClog_eq_width,rationalCalibrationWeightBound,
    pow_two]

private lemma binaryDiscreteInputExpr_size (n m J count zlo : BinaryRational) (i : Fin 5) :
    (binaryDiscreteInputExpr n m J count zlo i).size≤150 := by
  fin_cases i <;> norm_num [binaryDiscreteInputExpr,size,repeatedProduct_size]

private lemma binaryDiscreteInputExpr_leaves (n m J count zlo : BinaryRational) (i : Fin 5) (B : ℕ)
    (hB : 16≤B) (hn : RationalHeight n.value B) (hm : RationalHeight m.value B)
    (hJ : RationalHeight J.value B) (hC : RationalHeight count.value B)
    (hz : RationalHeight zlo.value B) :
    (binaryDiscreteInputExpr n m J count zlo i).leavesFit B := by
  have h1 : RationalHeight (1 : ℚ) B := rationalHeight_one.mono (by omega)
  have h2 : RationalHeight (2 : ℚ) B := (rationalHeight_natCast 2 1 (by decide)).mono (by omega)
  have hβ : RationalHeight ((4 : ℚ)^8) B := ((rationalHeight_natCast 4 2 (by decide)).pow 8).mono hB
  have hpow : (repeatedProduct (.node .mul (.atom (BinaryRational.ofRat 2)) (.atom m)) 32).leavesFit B :=
    repeatedProduct_leaves _ _ _ (by simpa only [leavesFit,BinaryRational.ofRat_value] using ⟨h2,hm⟩)
  fin_cases i <;> simp [binaryDiscreteInputExpr,leavesFit,h1,hβ,hn,hm,hJ,hC,hz,hpow]

def binaryDiscretePublicInputsWork (m B : ℕ) : ℕ :=
  4*(3*(B+1)+3)+4*m+5*(150*CalibrationBinaryExpr.workUnit 150 B+2)+10

theorem countedBinaryDiscretePublicInputs_bounds (n m J : ℕ) (zlo : BinaryRational) (B : ℕ)
    (hB : 16≤B) (hn : n≤2^B) (hm : m≤2^B) (hJ : J≤2^B)
    (hR : 4*(m-1).bits.length≤2^B) (hz : RationalHeight zlo.value B) :
    let q := countedBinaryDiscretePublicInputs n m J zlo
    (∀ i, RationalHeight (q.1 i).value (150*(B+1))) ∧ q.2≤binaryDiscretePublicInputsWork m B := by
  dsimp only
  let N := countedCalibrationNat n
  let M := countedCalibrationNat m
  let K := countedCalibrationNat J
  let R := countedCalibrationNat (4*(m-1).bits.length)
  let e := binaryDiscreteInputExpr N.1 M.1 K.1 R.1 zlo
  have hFit (i : Fin 5) : (e i).leavesFit B :=
    binaryDiscreteInputExpr_leaves _ _ _ _ _ i B hB
      (by rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hn)
      (by rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hm)
      (by rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hJ)
      (by rw [countedCalibrationNat_value]; exact rationalHeight_natCast _ _ hR) hz
  constructor
  · intro i
    simp only [countedBinaryDiscretePublicInputs,discreteInputs_get_ofFn,evaluate_value]
    exact ((e i).value_height B (hFit i)).mono (Nat.mul_le_mul_right _ (binaryDiscreteInputExpr_size _ _ _ _ _ i))
  · simp only [countedBinaryDiscretePublicInputs,discreteInputs_get_ofFn,binaryDiscretePublicInputsWork]
    have h1 := countedCalibrationNat_work n B hn
    have h2 := countedCalibrationNat_work m B hm
    have h3 := countedCalibrationNat_work J B hJ
    have h4 := countedCalibrationNat_work (4*(m-1).bits.length) B hR
    have hl := clog_two_le_self m
    rw [calibrationClog_eq_width] at hl
    have hSum : (∑ i : Fin 5, ((e i).evaluate.2+2))≤5*(150*workUnit 150 B+2) := by
      calc
        _ ≤ ∑ _i : Fin 5, (150*workUnit 150 B+2) := by
          apply Finset.sum_le_sum
          intro i _
          have hs := binaryDiscreteInputExpr_size N.1 M.1 K.1 R.1 zlo i
          exact Nat.add_le_add_right (((e i).evaluate_work 150 B (hFit i) hs).trans
            (Nat.mul_le_mul_right _ hs)) _
        _ = _ := by simp
    change N.2+M.2+K.2+R.2+4*(m-1).bits.length+(∑ i : Fin 5, ((e i).evaluate.2+2))+10≤_
    dsimp only [N,M,K,R,e] at hSum ⊢
    omega

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
variable {α : Type*} {N : α→ℕ}

lemma binaryDiscretePublicInputsWork_polynomial (hN : ∀ x,0<N x) {m B : α→ℕ}
    (hm : HasPolynomialWorkBound N m) (hB : HasPolynomialWorkBound N B) :
    HasPolynomialWorkBound N (fun x => binaryDiscretePublicInputsWork (m x) (B x)) ∧
    HasPolynomialWorkBound N (fun x => 150*(B x+1)) := by
  let c := HasPolynomialWorkBound.const N
  let add {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    HasPolynomialWorkBound.add hN hF hG
  let mul := @HasPolynomialWorkBound.mul α N
  have hWidth := mul (c 150) (add hB (c 1))
  have hUnit : HasPolynomialWorkBound N (fun x => CalibrationBinaryExpr.workUnit 150 (B x)) :=
    add (mul (c 3600) (HasPolynomialWorkBound.pow (add hWidth (c 2)) 3)) (c 1)
  exact ⟨add (add (add (mul (c 4) (add (mul (c 3) (add hB (c 1))) (c 3))) (mul (c 4) hm))
    (mul (c 5) (add (mul (c 150) hUnit) (c 2)))) (c 10),hWidth⟩

structure BinaryDiscreteStartup where
  lo : BinaryRational
  hi : BinaryRational
  grid : ℕ
  clockBits : ℕ
  inputs : Fin 5→BinaryRational
  target : BinaryPublicSearchResult
  policy : BinaryPublicSearchResult
  work : ℕ

def binaryDiscreteStartupLo : BinaryRational :=BinaryRational.ofRat (1/(2:ℚ)^67)

@[irreducible] private def discreteClockBitsRead (c : BinaryDiscreteClockScale) : ℕ :=c.bits
private lemma discreteClockBitsRead_eq (c : BinaryDiscreteClockScale) : discreteClockBitsRead c=c.bits := by
  unfold discreteClockBitsRead
  rfl

def countedBinaryDiscreteStartup (n m : ℕ) : BinaryDiscreteStartup :=
  let z := binaryDiscreteStartupLo
  let J := countedBinaryPublicGrid m z
  let x := countedBinaryDiscretePublicInputs n m J.1 z
  let T := countedBinaryFairStartup ((n+1)^2) (x.1 0) (x.1 1) (x.1 2)
  let P := countedBinaryFairStartup ((n+1)^2) (x.1 0) (x.1 3) (x.1 4)
  let c := countedBinaryDiscreteClockScale n m (2^67)
  ⟨z,BinaryRational.ofRat (1/4),J.1,discreteClockBitsRead c,x.1,T,P,J.2+x.2+T.work+P.work+c.work+1000⟩

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
open CalibrationBinaryExpr

lemma binaryDiscreteStartupLo_height : RationalHeight binaryDiscreteStartupLo.value 67 := by
  rw [binaryDiscreteStartupLo,BinaryRational.ofRat_value]
  simpa only [zero_add,mul_one,Nat.cast_ofNat] using rationalHeight_one.div
    ((rationalHeight_natCast 2 1 (by decide)).pow 67)

lemma countedBinaryDiscreteStartup_grid_le (n m : ℕ) : (countedBinaryDiscreteStartup n m).grid≤m := by
  change (countedBinaryPublicGrid m binaryDiscreteStartupLo).1≤m
  rw [countedBinaryPublicGrid_value,rationalFamilyGridSize_eq]
  apply familyGridSize_le
  norm_num [binaryDiscreteStartupLo,BinaryRational.ofRat_value]

def binaryDiscreteStartupInputWidth (n m J : ℕ) : ℕ :=n+m+J+100
def binaryDiscreteStartupAccuracyWidth (n m J : ℕ) : ℕ :=150*(binaryDiscreteStartupInputWidth n m J+1)
def binaryDiscreteStartupWork (n m J : ℕ) : ℕ :=
  binaryPublicGridWork (m+67+2)+binaryDiscretePublicInputsWork m (binaryDiscreteStartupInputWidth n m J)+
    2*binaryFairStartupWorkBound (binaryDiscreteStartupAccuracyWidth n m J)+
    binaryDiscreteClockScaleWork (n.bits.length+m.bits.length+(2^67:ℕ).bits.length+3)+1000

/-- The public startup has a measured hard bit-work bound and produces
all five rational query inputs with uniformly bounded representation width. -/
theorem countedBinaryDiscreteStartup_bounds (n m : ℕ) :
    let q := countedBinaryDiscreteStartup n m
    (∀ i,RationalHeight (q.inputs i).value (binaryDiscreteStartupAccuracyWidth n m q.grid)) ∧
      q.work≤binaryDiscreteStartupWork n m q.grid := by
  let z := binaryDiscreteStartupLo
  let J := countedBinaryPublicGrid m z
  let B := binaryDiscreteStartupInputWidth n m J.1
  let H := binaryDiscreteStartupAccuracyWidth n m J.1
  let x := countedBinaryDiscretePublicInputs n m J.1 z
  let T := countedBinaryFairStartup ((n+1)^2) (x.1 0) (x.1 1) (x.1 2)
  let P := countedBinaryFairStartup ((n+1)^2) (x.1 0) (x.1 3) (x.1 4)
  let c := countedBinaryDiscreteClockScale n m (2^67)
  have hB : 16≤B := by unfold B binaryDiscreteStartupInputWidth; omega
  have hNat (k : ℕ) (hk : k≤B) : k≤2^B :=
    (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_right (by decide) hk)
  have hN := hNat n (by unfold B binaryDiscreteStartupInputWidth; omega)
  have hM := hNat m (by unfold B binaryDiscreteStartupInputWidth; omega)
  have hJ := hNat J.1 (by unfold B binaryDiscreteStartupInputWidth; omega)
  have hCut : 4*(m-1).bits.length≤2^B := by
    rw [←calibrationClog_eq_width]
    have hLog := clog_two_le_self m
    have hPow := (Nat.lt_two_pow_self (n:=m)).le
    calc
      4*Nat.clog 2 m≤8*2^m := by omega
      _ = 2^(m+3) := by rw [pow_add,show (2:ℕ)^3=8 from rfl,mul_comm]
      _ ≤2^B := Nat.pow_le_pow_right (by decide) (by unfold B binaryDiscreteStartupInputWidth; omega)
  have hInput := countedBinaryDiscretePublicInputs_bounds n m J.1 z B hB hN hM hJ hCut
    (binaryDiscreteStartupLo_height.mono (by unfold B binaryDiscreteStartupInputWidth; omega))
  have hH : 4≤H := by unfold H binaryDiscreteStartupAccuracyWidth; omega
  have hN2 : (n+1)^2≤2^H := by
    have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n+1)).le 2
    have hp : (2^(n+1))^2=2^(2*(n+1)) := by rw [←pow_mul]; congr 1; omega
    rw [hp] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by
      unfold H binaryDiscreteStartupAccuracyWidth binaryDiscreteStartupInputWidth
      omega))
  have hT := countedBinaryFairStartup_work ((n+1)^2) (x.1 0) (x.1 1) (x.1 2) H hH hN2
    (hInput.1 0) (hInput.1 1) (hInput.1 2)
  have hP := countedBinaryFairStartup_work ((n+1)^2) (x.1 0) (x.1 3) (x.1 4) H hH hN2
    (hInput.1 0) (hInput.1 3) (hInput.1 4)
  have hGrid := countedBinaryPublicGrid_work m 67 z binaryDiscreteStartupLo_height
  have hClock := countedBinaryDiscreteClockScale_work n m (2^67)
  refine ⟨hInput.1,?_⟩
  change J.2+x.2+T.work+P.work+c.work+1000≤binaryDiscreteStartupWork n m J.1
  have hX := hInput.2
  change x.2≤binaryDiscretePublicInputsWork m B at hX
  change T.work≤binaryFairStartupWorkBound H at hT
  change P.work≤binaryFairStartupWorkBound H at hP
  change J.2≤_ at hGrid
  change c.work≤_ at hClock
  change J.2+x.2+T.work+P.work+c.work+1000≤
    binaryPublicGridWork (m+67+2)+binaryDiscretePublicInputsWork m B+
      2*binaryFairStartupWorkBound H+
      binaryDiscreteClockScaleWork (n.bits.length+m.bits.length+(2^67:ℕ).bits.length+3)+1000
  omega

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
variable {α : Type*} {N : α→ℕ}

set_option maxRecDepth 2048 in
/-- Public startup work is polynomial uniformly in the three integer dimensions. -/
theorem binaryDiscreteStartupWork_polynomial (hN : ∀ x,0<N x)
    {n m J : α→ℕ} (hn : HasPolynomialWorkBound N n)
    (hm : HasPolynomialWorkBound N m) (hJ : HasPolynomialWorkBound N J) :
    HasPolynomialWorkBound N (fun x => binaryDiscreteStartupWork (n x) (m x) (J x)) ∧
    HasPolynomialWorkBound N (fun x => binaryDiscreteStartupAccuracyWidth (n x) (m x) (J x)) := by
  let c := HasPolynomialWorkBound.const N
  let add {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    HasPolynomialWorkBound.add hN hF hG
  let mul := @HasPolynomialWorkBound.mul α N
  let pow := @HasPolynomialWorkBound.pow α N
  let unit {F : α→ℕ} (k : ℕ) (hF : HasPolynomialWorkBound N F) :=
    add (mul (c 3600) (pow (add (mul (c k) (add hF (c 1))) (c 2)) 3)) (c 1)
  let search {F : α→ℕ} (hF : HasPolynomialWorkBound N F) :=
    add (add (mul (mul (c 3) (add hF (c 1)))
      (add (mul (c 7000) (pow (add (mul (c 2) (add hF (c 1))) (c 4)) 3)) (c 5)))
      (mul (c 12) (add hF (c 1)))) (c 35)
  let fair {F : α→ℕ} (hF : HasPolynomialWorkBound N F) :
      HasPolynomialWorkBound N (fun x => binaryFairStartupWorkBound (F x)) := by
    have h1 := add (mul (c 3) (add hF (c 1))) (c 3)
    have h2 := add h1 (mul (c 20) (unit 20 hF))
    have h3 := add h2 (mul (c 5) (mul (c 3600) (pow (add (mul (c 4) hF) (c 15)) 3)))
    have h4 := add h3 (c 8)
    have h5 := add h4 (search (mul (c 20) (add hF (c 1))))
    exact add h5 (c 8)
  have hB : HasPolynomialWorkBound N (fun x => binaryDiscreteStartupInputWidth (n x) (m x) (J x)) :=
    add (add (add hn hm) hJ) (c 100)
  have hInputs := binaryDiscretePublicInputsWork_polynomial hN hm hB
  have hH : HasPolynomialWorkBound N (fun x => binaryDiscreteStartupAccuracyWidth (n x) (m x) (J x)) := hInputs.2
  have hGridB := add (add hm (c 67)) (c 2)
  have hGrid : HasPolynomialWorkBound N (fun x => binaryPublicGridWork (m x+67+2)) :=
    add (add (add (mul (c 6) (add hGridB (c 2))) (mul (c 5) (unit 5 hGridB)))
      (mul (c 60) (pow (add (mul (c 5) (add hGridB (c 1))) (c 3)) 2))) (c 3)
  have hnBits : HasPolynomialWorkBound N (fun x => (n x).bits.length) := hn.of_le (fun x => by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n x)))
  have hmBits : HasPolynomialWorkBound N (fun x => (m x).bits.length) := hm.of_le (fun x => by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=m x)))
  have hClockB := add (add (add hnBits hmBits) (c ((2^67:ℕ).bits.length))) (c 3)
  have hClock := binaryDiscreteClockScaleWork_polynomial hN hClockB
  have hFair : HasPolynomialWorkBound N (fun x => binaryFairStartupWorkBound (binaryDiscreteStartupAccuracyWidth (n x) (m x) (J x))) := fair hH
  exact ⟨add (add (add (add hGrid hInputs.1) (mul (c 2) hFair)) hClock) (c 1000),hH⟩

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability

lemma countedBinaryDiscreteStartup_grid (x : DiscreteExecutionParameters) :
    (countedBinaryDiscreteStartup x.n x.m).grid=x.grid := by
  change (countedBinaryPublicGrid x.m binaryDiscreteStartupLo).1=x.grid
  rw [countedBinaryPublicGrid_value,rationalFamilyGridSize_eq]
  norm_num [DiscreteExecutionParameters.grid,DiscreteExecutionParameters.lo,DiscreteExecutionParameters.loRat,
    binaryDiscreteStartupLo,BinaryRational.ofRat_value]

private lemma discreteStartup_clock_eq (n m : ℕ) :
    (countedBinaryDiscreteStartup n m).clockBits=discreteClockBitsRead (countedBinaryDiscreteClockScale n m (2^67)) := rfl

lemma countedBinaryDiscreteStartup_clockBits (x : DiscreteExecutionParameters) :
    (countedBinaryDiscreteStartup x.n x.m).clockBits=x.clockBits := by
  rw [discreteStartup_clock_eq]
  exact (discreteClockBitsRead_eq _).trans x.clockBits_eq_computed.symm

private lemma discreteStartup_inputs_eq (n m : ℕ) :
    (countedBinaryDiscreteStartup n m).inputs=
      (countedBinaryDiscretePublicInputs n m (countedBinaryPublicGrid m binaryDiscreteStartupLo).1 binaryDiscreteStartupLo).1 := rfl

/-- The five computed rational values are the inputs of the exact public
schedules used by the statistical learner. -/
theorem countedBinaryDiscreteStartup_inputs (x : DiscreteExecutionParameters) :
    let q := countedBinaryDiscreteStartup x.n x.m
    (q.inputs 0).value=rationalCalibrationWeightBound x.m ∧
    (q.inputs 1).value=x.targetAccuracy ∧ (q.inputs 2).value=x.targetFailure ∧
    (q.inputs 3).value=x.policyAccuracy ∧ (q.inputs 4).value=x.policyFailure := by
  have hJ := countedBinaryDiscreteStartup_grid x
  change (countedBinaryPublicGrid x.m binaryDiscreteStartupLo).1=x.grid at hJ
  have h := countedBinaryDiscretePublicInputs_value x.n x.m x.grid binaryDiscreteStartupLo
  dsimp only
  rw [discreteStartup_inputs_eq,hJ]
  simpa only [DiscreteExecutionParameters.targetAccuracy,DiscreteExecutionParameters.targetFailure,
    DiscreteExecutionParameters.policyAccuracy,DiscreteExecutionParameters.policyFailure,
    DiscreteExecutionParameters.loRat,binaryDiscreteStartupLo,BinaryRational.ofRat_value] using h

private lemma discreteStartup_target_eq (n m : ℕ) :
    let q := countedBinaryDiscreteStartup n m
    q.target=countedBinaryFairStartup ((n+1)^2) (q.inputs 0) (q.inputs 1) (q.inputs 2) := rfl
private lemma discreteStartup_policy_eq (n m : ℕ) :
    let q := countedBinaryDiscreteStartup n m
    q.policy=countedBinaryFairStartup ((n+1)^2) (q.inputs 0) (q.inputs 3) (q.inputs 4) := rfl

private lemma keyPrecision_congr {n m : ℕ} [NeZero m] {h h' : ℝ} (e : h=h')
    {hh : h∈Set.Ioo (0:ℝ) 1} {hh' : h'∈Set.Ioo (0:ℝ) 1} :
    keyPublicFairPrecision n m h hh=keyPublicFairPrecision n m h' hh' := by subst h'; rfl

private lemma confidenceLevel_congr {p p' : ℚ} (e : p=p')
    (H : ∃ j : ℕ,(1/4:ℚ)^j≤p) (H' : ∃ j : ℕ,(1/4:ℚ)^j≤p') :
    (countedConfidenceLevel p H).1=(countedConfidenceLevel p' H').1 := by subst p'; rfl

/-- The measured searches compute both least recursion levels, both clock
precisions and both confidence-copy counts of the actual schedules. -/
theorem countedBinaryDiscreteStartup_schedules (x : DiscreteExecutionParameters) :
    let q := countedBinaryDiscreteStartup x.n x.m
    q.target.level=x.targetSchedule.level ∧ q.target.precision=x.targetSchedule.bits ∧
      q.target.halfCopies=(countedConfidenceLevel x.targetSchedule.failure x.targetSchedule.confidence).1 ∧
    q.policy.level=x.policySchedule.level ∧ q.policy.precision=x.policySchedule.bits ∧
      q.policy.halfCopies=(countedConfidenceLevel x.policySchedule.failure x.policySchedule.confidence).1 := by
  let q := countedBinaryDiscreteStartup x.n x.m
  have h := countedBinaryDiscreteStartup_inputs x
  have hb : (q.inputs 0).value=rationalCalibrationWeightBound x.m := h.1
  have h1 : (q.inputs 1).value=x.targetAccuracy := h.2.1
  have h2 : (q.inputs 2).value=x.targetFailure := h.2.2.1
  have h3 : (q.inputs 3).value=x.policyAccuracy := h.2.2.2.1
  have h4 : (q.inputs 4).value=x.policyFailure := h.2.2.2.2
  have ht : ((q.inputs 1).value:ℝ)∈Set.Ioo (0:ℝ) 1 := by rw [h1]; exact x.targetAccuracy_mem
  have htp : ((q.inputs 2).value:ℝ)∈Set.Ioo (0:ℝ) 1 := by rw [h2]; exact x.targetFailure_mem
  have hp : ((q.inputs 3).value:ℝ)∈Set.Ioo (0:ℝ) 1 := by rw [h3]; exact x.policyAccuracy_mem
  have hpp : ((q.inputs 4).value:ℝ)∈Set.Ioo (0:ℝ) 1 := by rw [h4]; exact x.policyFailure_mem
  have hT := countedBinaryKeyStartup_value (n:=x.n) (m:=x.m) (q.inputs 0) (q.inputs 1) (q.inputs 2) hb ht htp
  have hP := countedBinaryKeyStartup_value (n:=x.n) (m:=x.m) (q.inputs 0) (q.inputs 3) (q.inputs 4) hb hp hpp
  have hQT := discreteStartup_target_eq x.n x.m
  have hQP := discreteStartup_policy_eq x.n x.m
  rw [←hQT] at hT
  rw [←hQP] at hP
  have hTL := hT.1
  have hTB := hT.2.1
  have hTC := hT.2.2
  have hPL := hP.1
  have hPB := hP.2.1
  have hPC := hP.2.2
  have hTL' : keyPublicFairLevel x.m ((q.inputs 1).value:ℝ)=x.targetSchedule.level := by rw [h1]; rfl
  have hPL' : keyPublicFairLevel x.m ((q.inputs 3).value:ℝ)=x.policySchedule.level := by rw [h3]; rfl
  have hTB' : keyPublicFairPrecision x.n x.m ((q.inputs 1).value:ℝ) ht=x.targetSchedule.bits := by
    exact keyPrecision_congr (hh:=ht) (hh':=x.targetAccuracy_mem) (congrArg (fun a : ℚ => (a:ℝ)) h1)
  have hPB' : keyPublicFairPrecision x.n x.m ((q.inputs 3).value:ℝ) hp=x.policySchedule.bits := by
    exact keyPrecision_congr (hh:=hp) (hh':=x.policyAccuracy_mem) (congrArg (fun a : ℚ => (a:ℝ)) h3)
  have hTC' := confidenceLevel_congr h2
    (nativePublicFairSchedule ((x.n+1)^2) x.m (q.inputs 1).value (q.inputs 2).value ht htp).confidence
    x.targetSchedule.confidence
  have hPC' := confidenceLevel_congr h4
    (nativePublicFairSchedule ((x.n+1)^2) x.m (q.inputs 3).value (q.inputs 4).value hp hpp).confidence
    x.policySchedule.confidence
  exact ⟨hTL.trans hTL',hTB.trans hTB',hTC.trans hTC',hPL.trans hPL',hPB.trans hPB',hPC.trans hPC'⟩

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis

/-- The complete public setup, including all parameter encodings and searches,
has a single polynomial hard work bound before the observations are read. -/
theorem countedBinaryDiscreteStartup_work_polynomial :
    HasPolynomialWorkBound DiscreteExecutionParameters.size
      (fun x : DiscreteExecutionParameters => (countedBinaryDiscreteStartup x.n x.m).work) := by
  have hn : HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => x.n) :=
    (HasPolynomialWorkBound.size DiscreteExecutionParameters.size).of_le (fun x => by
      unfold DiscreteExecutionParameters.size; omega)
  have hm : HasPolynomialWorkBound DiscreteExecutionParameters.size (fun x => x.m) :=
    (HasPolynomialWorkBound.size DiscreteExecutionParameters.size).of_le (fun x => by
      unfold DiscreteExecutionParameters.size; omega)
  have hJ : HasPolynomialWorkBound DiscreteExecutionParameters.size DiscreteExecutionParameters.grid :=
    hm.of_le DiscreteExecutionParameters.grid_le
  apply (binaryDiscreteStartupWork_polynomial DiscreteExecutionParameters.size_pos hn hm hJ).1.of_le
  intro x
  have h := (countedBinaryDiscreteStartup_bounds x.n x.m).2
  rw [countedBinaryDiscreteStartup_grid x] at h
  exact h

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis

lemma countedBinaryDiscreteStartup_coefficients (x : DiscreteExecutionParameters) :
    (countedBinaryDiscreteStartup x.n x.m).lo=BinaryRational.ofRat x.loRat ∧
      (countedBinaryDiscreteStartup x.n x.m).hi=BinaryRational.ofRat (1/4) := ⟨rfl,rfl⟩

end ProphetSecretary.Statistics.Calibration
