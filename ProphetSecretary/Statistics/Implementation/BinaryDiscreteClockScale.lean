import ProphetSecretary.Statistics.BinaryNaturalExpressions
import ProphetSecretary.Statistics.DiscreteClockScales
import ProphetSecretary.Analysis.PolynomialWorkBound

/-!
# Computed binary precision for discrete calibration

At the public reciprocal endpoint, the precision demand is an integer.
Binary multiplication, ceiling logarithms and a word comparison therefore
compute the exact maximum schedule without a rational ceiling operation.
-/
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis

lemma discreteClockDemand_reciprocal (n m zInv : ℕ) :
    discreteClockDemand n m (1/(zInv:ℝ))=
      max (m^3*(n+1)^2) (m^2*(1+4*Nat.clog 2 m)^2*zInv) := by
  unfold discreteClockDemand discretePolicyAccuracy calibratedCountCutoff
  have h : (m:ℝ)/((1/(zInv:ℝ))/((m:ℝ)*(1+4*(Nat.clog 2 m:ℝ))^2))=
      ((m^2*(1+4*Nat.clog 2 m)^2*zInv:ℕ):ℝ) := by
    push_cast
    simp only [div_eq_mul_inv,one_mul,mul_inv_rev,inv_inv]
    ring
  rw [h,Nat.ceil_natCast]

private def discreteClockValidationExpr (n m : ℕ) : PublicNaturalExpression :=
  let N := PublicNaturalExpression.add (.literal n) (.literal 1)
  .mul (.mul (.mul (.literal m) (.literal m)) (.literal m)) (.mul N N)

private def discreteClockPrecisionExpr (m zInv : ℕ) : PublicNaturalExpression :=
  let L := PublicNaturalExpression.add (.literal 1) (.mul (.literal 4) (.ceilLog (.literal m)))
  .mul (.mul (.mul (.literal m) (.literal m)) (.mul L L)) (.literal zInv)

private lemma discreteClockValidationExpr_value (n m : ℕ) :
    (discreteClockValidationExpr n m).value=m^3*(n+1)^2 := by
  simp only [discreteClockValidationExpr,PublicNaturalExpression.value]
  ring

private lemma discreteClockPrecisionExpr_value (m zInv : ℕ) :
    (discreteClockPrecisionExpr m zInv).value=m^2*(1+4*Nat.clog 2 m)^2*zInv := by
  simp only [discreteClockPrecisionExpr,PublicNaturalExpression.value]
  ring

def countedDiscreteClockMaximum (x y : List Bool) : List Bool×ℕ :=
  let d := max x.length y.length
  let q := countedBinarySubtract d x y false
  (if q.1.2 then y else x,q.2+3)

lemma countedDiscreteClockMaximum_value (x y : List Bool) :
    binaryWordValue (countedDiscreteClockMaximum x y).1=max (binaryWordValue x) (binaryWordValue y) := by
  have h := countedBinarySubtract_borrow_iff (max x.length y.length) x y false (le_max_left _ _) (le_max_right _ _)
  simp only [bitDigit,Bool.false_eq_true,ite_false,add_zero] at h
  dsimp only [countedDiscreteClockMaximum]
  split_ifs with hc
  · exact (max_eq_right (h.mp hc).le).symm
  · exact (max_eq_left (Nat.le_of_not_gt (fun hn => hc (h.mpr hn)))).symm

lemma countedDiscreteClockMaximum_length (x y : List Bool) :
    (countedDiscreteClockMaximum x y).1.length≤max x.length y.length := by
  dsimp only [countedDiscreteClockMaximum]
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma countedDiscreteClockMaximum_work (x y : List Bool) :
    (countedDiscreteClockMaximum x y).2=14*(max x.length y.length)+4 := by
  simp only [countedDiscreteClockMaximum,countedBinarySubtract_work]

structure BinaryDiscreteClockScale where
  bits : ℕ
  work : ℕ

def countedBinaryDiscreteClockScale (n m zInv : ℕ) : BinaryDiscreteClockScale :=
  let a := (discreteClockValidationExpr n m).evaluate
  let b := (discreteClockPrecisionExpr m zInv).evaluate
  let q := countedDiscreteClockMaximum a.1 b.1
  let c := countedPublicCeilLog q.1
  ⟨binaryWordValue c.1,a.2+b.2+q.2+c.2+3*c.1.length+12⟩

lemma countedBinaryDiscreteClockScale_value (n m zInv : ℕ) :
    (countedBinaryDiscreteClockScale n m zInv).bits=discreteClockBits n m (1/(zInv:ℝ)) := by
  simp only [countedBinaryDiscreteClockScale,countedPublicCeilLog_value,countedDiscreteClockMaximum_value,
    PublicNaturalExpression.evaluate_value,discreteClockValidationExpr_value,discreteClockPrecisionExpr_value,
    discreteClockBits,discreteClockDemand_reciprocal]

def binaryDiscreteClockScaleWork (B : ℕ) : ℕ :=
  2*64*PublicNaturalExpression.workUnit 64 B+42*(64*(B+1))+66

set_option maxHeartbeats 400000 in
lemma countedBinaryDiscreteClockScale_bounds (n m zInv B : ℕ)
    (hn : n.bits.length≤B) (hm : m.bits.length≤B) (hz : zInv.bits.length≤B) (hB : 3≤B) :
    (countedBinaryDiscreteClockScale n m zInv).bits≤64*(B+1) ∧
    (countedBinaryDiscreteClockScale n m zInv).work≤binaryDiscreteClockScaleWork B := by
  generalize ha : (discreteClockValidationExpr n m).evaluate=a
  generalize hb : (discreteClockPrecisionExpr m zInv).evaluate=b
  let q := countedDiscreteClockMaximum a.1 b.1
  let c := countedPublicCeilLog q.1
  have h1 : (1:ℕ).bits.length≤B := by change 1≤B; omega
  have h4 : (4:ℕ).bits.length≤B := by change 3≤B; exact hB
  have hA : (discreteClockValidationExpr n m).leavesFit B := by
    simp only [discreteClockValidationExpr,PublicNaturalExpression.leavesFit]
    exact ⟨⟨⟨hm,hm⟩,hm⟩,⟨⟨hn,h1⟩,⟨hn,h1⟩⟩⟩
  have hP : (discreteClockPrecisionExpr m zInv).leavesFit B := by
    simp only [discreteClockPrecisionExpr,PublicNaturalExpression.leavesFit]
    exact ⟨⟨⟨hm,hm⟩,⟨⟨h1,h4,hm⟩,⟨h1,h4,hm⟩⟩⟩,hz⟩
  have hAs : (discreteClockValidationExpr n m).size≤64 := by simp [discreteClockValidationExpr,PublicNaturalExpression.size]
  have hPs : (discreteClockPrecisionExpr m zInv).size≤64 := by simp [discreteClockPrecisionExpr,PublicNaturalExpression.size]
  have hAL : a.1.length≤64*(B+1) := by
    rw [←ha]
    exact ((discreteClockValidationExpr n m).evaluate_length B hA).trans (Nat.mul_le_mul_right (B+1) hAs)
  have hBL : b.1.length≤64*(B+1) := by
    rw [←hb]
    exact ((discreteClockPrecisionExpr m zInv).evaluate_length B hP).trans (Nat.mul_le_mul_right (B+1) hPs)
  have hAW : a.2≤64*PublicNaturalExpression.workUnit 64 B := by
    rw [←ha]
    exact ((discreteClockValidationExpr n m).evaluate_work 64 B hA hAs).trans (Nat.mul_le_mul_right _ hAs)
  have hBW : b.2≤64*PublicNaturalExpression.workUnit 64 B := by
    rw [←hb]
    exact ((discreteClockPrecisionExpr m zInv).evaluate_work 64 B hP hPs).trans (Nat.mul_le_mul_right _ hPs)
  have hQ : q.1.length≤64*(B+1) := (countedDiscreteClockMaximum_length _ _).trans (max_le hAL hBL)
  have hQW : q.2≤14*(64*(B+1))+4 := by
    rw [countedDiscreteClockMaximum_work]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 14 (max_le hAL hBL)) 4
  have hCL : c.1.length≤64*(B+1) := (countedPublicCeilLog_length q.1).trans hQ
  have hCW : c.2≤25*(64*(B+1)+2) := (countedPublicCeilLog_work q.1).trans (by gcongr)
  have hBits : binaryWordValue c.1≤64*(B+1) := by
    rw [countedPublicCeilLog_value]
    exact Nat.clog_le_of_le_pow ((binaryWordValue_lt_pow q.1).le.trans (Nat.pow_le_pow_right (by decide) hQ))
  have hWork : a.2+b.2+q.2+c.2+3*c.1.length+12≤binaryDiscreteClockScaleWork B := by
    unfold binaryDiscreteClockScaleWork
    omega
  constructor
  · simpa only [countedBinaryDiscreteClockScale,ha,hb] using hBits
  · simpa only [countedBinaryDiscreteClockScale,ha,hb] using hWork

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis

/-- The public startup has a hard work bound depending only on its input widths. -/
theorem countedBinaryDiscreteClockScale_work (n m zInv : ℕ) :
    (countedBinaryDiscreteClockScale n m zInv).work≤
      binaryDiscreteClockScaleWork (n.bits.length+m.bits.length+zInv.bits.length+3) :=
  (countedBinaryDiscreteClockScale_bounds n m zInv _ (by omega) (by omega) (by omega) (by omega)).2

variable {α : Type*} {N : α→ℕ}
lemma binaryDiscreteClockScaleWork_polynomial (hN : ∀ x,0<N x) {B : α→ℕ}
    (hB : HasPolynomialWorkBound N B) :
    HasPolynomialWorkBound N (fun x => binaryDiscreteClockScaleWork (B x)) := by
  let c := HasPolynomialWorkBound.const N
  let add {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    HasPolynomialWorkBound.add hN hF hG
  let A := HasPolynomialWorkBound.mul (c 64) (add hB (c 1))
  have hW : HasPolynomialWorkBound N (fun x => PublicNaturalExpression.workUnit 64 (B x)) :=
    HasPolynomialWorkBound.mul (c 200) (HasPolynomialWorkBound.pow (add A (c 3)) 2)
  exact add (add (HasPolynomialWorkBound.mul (c (2*64)) hW)
    (HasPolynomialWorkBound.mul (c 42) A)) (c 66)

end ProphetSecretary.Statistics.Calibration
