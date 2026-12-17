import ProphetSecretary.Statistics.BinaryCalibrationPrimitive

/-! # Counted expression powers for public integer parameters -/

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis

namespace CalibrationBinaryExpr

def repeatedProduct (x : CalibrationBinaryExpr) : ℕ → CalibrationBinaryExpr
  | 0 => .atom 1
  | k+1 => .node .mul (repeatedProduct x k) x

@[simp] lemma repeatedProduct_value (x : CalibrationBinaryExpr) (k : ℕ) :
    (repeatedProduct x k).value=x.value^k := by
  induction k with
  | zero => simp [repeatedProduct,value,BinaryRational.one_value]
  | succ k ih => simp only [repeatedProduct,value,rationalCalibrationOp,ih,pow_succ]

lemma repeatedProduct_size (x : CalibrationBinaryExpr) (k : ℕ) :
    (repeatedProduct x k).size=1+k*(x.size+1) := by
  induction k with
  | zero => simp [repeatedProduct,size]
  | succ k ih => simp only [repeatedProduct,size,ih,Nat.succ_mul]; omega

lemma repeatedProduct_leaves (x : CalibrationBinaryExpr) (k B : ℕ) (h : x.leavesFit B) :
    (repeatedProduct x k).leavesFit B := by
  induction k with
  | zero =>
    simp only [repeatedProduct,leavesFit,BinaryRational.one_value]
    exact rationalHeight_one.mono (Nat.zero_le _)
  | succ k ih => exact ⟨ih,h⟩

end CalibrationBinaryExpr

end ProphetSecretary.Statistics.Calibration
