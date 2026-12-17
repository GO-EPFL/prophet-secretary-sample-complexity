import ProphetSecretary.Statistics.Implementation.SharedPilotRationalPreparation
import ProphetSecretary.Analysis.BinaryRationalWork

/-! # Counted binary tagged comparisons and exact unit display -/
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Analysis

abbrev BinaryTaggedValue := BinaryRational × BinaryRational

def binaryTaggedValue (x : BinaryTaggedValue) : ℚ × ℚ := (x.1.value,x.2.value)

def BinaryTaggedHeight (B : ℕ) (x : BinaryTaggedValue) : Prop :=
  RationalHeight x.1.value B ∧ RationalHeight x.2.value B

def countedBinaryLE (x y : BinaryRational) : Bool × ℕ := x.storage.countedLE y.storage

lemma countedBinaryLE_value (x y : BinaryRational) :
    (countedBinaryLE x y).1 = true ↔ x.value ≤ y.value :=
  BinaryFraction.countedLE_correct _ _ x.storage_denominator_pos y.storage_denominator_pos

lemma countedBinaryLE_work (x y : BinaryRational) (B : ℕ)
    (hx : RationalHeight x.value B) (hy : RationalHeight y.value B) :
    (countedBinaryLE x y).2 ≤ 3400*(B+2)^3 :=
  BinaryFraction.countedLE_work _ _ (B+1) (x.storage_width B hx) (y.storage_width B hy)
    x.storage_denominator_pos y.storage_denominator_pos

def countedBinaryTaggedLT (x y : BinaryTaggedValue) : Bool × ℕ :=
  let a := countedBinaryLE y.1 x.1
  let b := countedBinaryLE x.1 y.1
  let c := countedBinaryLE y.2 x.2
  (!a.1 || (b.1 && !c.1),a.2+b.2+c.2+5)

lemma countedBinaryTaggedLT_value (x y : BinaryTaggedValue) :
    (countedBinaryTaggedLT x y).1 = true ↔
      (toLex (binaryTaggedValue x) : Lex (ℚ × ℚ)) < toLex (binaryTaggedValue y) := by
  have hn (a b : BinaryRational) : ((countedBinaryLE a b).1 ≠ true) ↔ b.value<a.value :=
    (not_congr (countedBinaryLE_value a b)).trans not_le
  simp only [countedBinaryTaggedLT, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, hn, countedBinaryLE_value, binaryTaggedValue, Prod.Lex.lt_iff]
  constructor
  · rintro (h|⟨h,h'⟩)
    · exact Or.inl h
    · rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h,h'⟩
  · rintro (h|⟨h,h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.le,h'⟩

lemma countedBinaryTaggedLT_work (x y : BinaryTaggedValue) (B : ℕ)
    (hx : BinaryTaggedHeight B x) (hy : BinaryTaggedHeight B y) :
    (countedBinaryTaggedLT x y).2 ≤ 10210*(B+2)^3 := by
  have h₁ := countedBinaryLE_work y.1 x.1 B hy.1 hx.1
  have h₂ := countedBinaryLE_work x.1 y.1 B hx.1 hy.1
  have h₃ := countedBinaryLE_work y.2 x.2 B hy.2 hx.2
  have h₄ : 1≤(B+2)^3 := Nat.one_le_pow _ _ (by omega)
  dsimp only [countedBinaryTaggedLT]
  omega

lemma binaryOpValue (op : BinaryFraction.Operation) (x y : BinaryRational) :
    (BinaryRational.countedOperation op x y).1.value =
      match op with
      | .add => x.value+y.value
      | .sub => x.value-y.value
      | .mul => x.value*y.value
      | .div => x.value/y.value
      | .minimum => min x.value y.value
      | .maximum => max x.value y.value := by
  rw [BinaryRational.countedOperation_value]
  cases op
  · exact BinaryRational.add_value _ _
  · exact BinaryRational.sub_value _ _
  · exact BinaryRational.mul_value _ _
  · exact BinaryRational.div_value _ _
  · exact BinaryRational.min_value _ _
  · exact BinaryRational.max_value _ _

lemma binaryZeroHeight (B : ℕ) : RationalHeight (0:BinaryRational).value B := by
  rw [BinaryRational.zero_value]
  exact rationalHeight_zero.mono (Nat.zero_le _)

lemma binaryOneHeight (B : ℕ) : RationalHeight (1:BinaryRational).value B := by
  rw [BinaryRational.one_value]
  exact rationalHeight_one.mono (Nat.zero_le _)


def binaryRetain (t z : BinaryTaggedValue) : BinaryRational × ℕ :=
  let c := countedBinaryTaggedLT t z
  (if c.1 then z.1 else 0,c.2+2)

lemma binaryRetain_value (t z : BinaryTaggedValue) :
    (binaryRetain t z).1.value=countedRetain (binaryTaggedValue t) (binaryTaggedValue z) := by
  unfold binaryRetain countedRetain
  dsimp only
  by_cases h : (countedBinaryTaggedLT t z).1=true
  · rw [if_pos h,if_pos ((countedBinaryTaggedLT_value t z).mp h)]
    rfl
  · rw [if_neg h,if_neg (mt (countedBinaryTaggedLT_value t z).mpr h),BinaryRational.zero_value]

lemma binaryRetain_height (B : ℕ) (t z : BinaryTaggedValue) (hz : BinaryTaggedHeight B z) :
    RationalHeight (binaryRetain t z).1.value B := by
  unfold binaryRetain
  dsimp only
  split_ifs
  · exact hz.1
  · exact binaryZeroHeight B

lemma binaryRetain_work (B : ℕ) (t z : BinaryTaggedValue)
    (ht : BinaryTaggedHeight B t) (hz : BinaryTaggedHeight B z) :
    (binaryRetain t z).2≤10220*(B+2)^3 := by
  have h := countedBinaryTaggedLT_work t z B ht hz
  have hp := Nat.one_le_pow 3 (B+2) (by omega)
  dsimp only [binaryRetain]
  omega

def binaryUnitDisplay (H : BinaryRational) (t z : BinaryTaggedValue) : BinaryRational × ℕ :=
  let r := binaryRetain t z
  let d := BinaryRational.countedOperation .div r.1 H
  let a := BinaryRational.countedOperation .minimum 1 d.1
  let b := BinaryRational.countedOperation .maximum 0 a.1
  (b.1,r.2+d.2+a.2+b.2+6)

lemma binaryUnitDisplay_value (H : BinaryRational) (t z : BinaryTaggedValue) :
    (binaryUnitDisplay H t z).1.value=(countedUnitDisplay H.value (binaryTaggedValue t) (binaryTaggedValue z)).1 := by
  simp only [binaryUnitDisplay,binaryOpValue,binaryRetain_value,countedUnitDisplay,
    BinaryRational.one_value,BinaryRational.zero_value]

lemma binaryUnitDisplay_height (H : BinaryRational) (t z : BinaryTaggedValue) {B S : ℕ}
    (hH : RationalHeight H.value S) (hz : BinaryTaggedHeight B z) :
    RationalHeight (binaryUnitDisplay H t z).1.value (B+S) := by
  rw [binaryUnitDisplay_value]
  exact countedUnitDisplay_height _ _ _ hH hz.1

lemma binaryUnitDisplay_work (H : BinaryRational) (t z : BinaryTaggedValue) (B S : ℕ)
    (hH : RationalHeight H.value S) (ht : BinaryTaggedHeight B t) (hz : BinaryTaggedHeight B z) :
    (binaryUnitDisplay H t z).2≤22000*(B+S+2)^3 := by
  let r := binaryRetain t z
  let d := BinaryRational.countedOperation .div r.1 H
  let a := BinaryRational.countedOperation .minimum 1 d.1
  have hR : RationalHeight r.1.value B := binaryRetain_height B t z hz
  have hD : RationalHeight d.1.value (B+S) := by
    dsimp only [d]
    rw [binaryOpValue]
    exact hR.div hH
  have hA : RationalHeight a.1.value (B+S) := by
    dsimp only [a]
    rw [binaryOpValue,BinaryRational.one_value]
    simpa only [Nat.zero_max] using rationalHeight_one.min hD
  have hWr := binaryRetain_work B t z ht hz
  have hWd := BinaryRational.countedOperation_work .div r.1 H (B+S)
    (hR.mono (by omega)) (hH.mono (by omega))
  have hWa := BinaryRational.countedOperation_work .minimum 1 d.1 (B+S) (binaryOneHeight _) hD
  have hWb := BinaryRational.countedOperation_work .maximum 0 a.1 (B+S) (binaryZeroHeight _) hA
  change d.2≤3600*(B+S+2)^3 at hWd
  change a.2≤3600*(B+S+2)^3 at hWa
  have hp : 1≤(B+S+2)^3 := Nat.one_le_pow 3 _ (by omega)
  have hpow : (B+2)^3≤(B+S+2)^3 := Nat.pow_le_pow_left (by omega) 3
  have hWr' : r.2≤10220*(B+S+2)^3 := hWr.trans (Nat.mul_le_mul_left _ hpow)
  change r.2+d.2+a.2+(BinaryRational.countedOperation .maximum 0 a.1).2+6≤_
  omega

end ProphetSecretary.Statistics.SharedPilot
