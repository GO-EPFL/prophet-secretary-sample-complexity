import ProphetSecretary.Statistics.BinaryPublicGrid
import ProphetSecretary.Statistics.SharedPilotFiniteBitUpper
import ProphetSecretary.Analysis.PolynomialWorkBound

/-! # Computing the sample budget from rational epsilon -/

open scoped Classical
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Analysis ProphetSecretary.Statistics.Calibration
open CalibrationBinaryExpr

private def epsilonGridExpr (ε : BinaryRational) : CalibrationBinaryExpr :=
  .node .sub (.atom (BinaryRational.ofRat (1/4)))
    (.node .div (.atom (BinaryRational.ofRat 1)) (.atom ε))

/-- Reuse the counted ceiling computation with grid width `1/epsilon`. -/
def countedEpsilonBlocks (A : ℕ) (ε : BinaryRational) : ℕ × ℕ :=
  let e := (epsilonGridExpr ε).evaluate
  let q := countedBinaryPublicGrid A e.1
  (q.1,e.2+q.2+5)

lemma countedEpsilonBlocks_value (A : ℕ) (ε : BinaryRational) :
    (countedEpsilonBlocks A ε).1=Nat.ceil ((A:ℝ)/(ε.value:ℝ)) := by
  unfold countedEpsilonBlocks
  dsimp only
  rw [countedBinaryPublicGrid_value,rationalFamilyGridSize_eq]
  unfold familyGridSize
  congr 1
  rw [CalibrationBinaryExpr.evaluate_value]
  simp only [epsilonGridExpr,CalibrationBinaryExpr.value,rationalCalibrationOp,
    BinaryRational.ofRat_value,Rat.cast_sub,Rat.cast_div,Rat.cast_one]
  norm_num
  ring

def epsilonBlocksWork (A B : ℕ) : ℕ :=
  5*CalibrationBinaryExpr.workUnit 5 (B+3)+binaryPublicGridWork (A+5*(B+4)+2)+5

lemma countedEpsilonBlocks_work (A B : ℕ) (ε : BinaryRational) (hε : RationalHeight ε.value B) :
    (countedEpsilonBlocks A ε).2≤epsilonBlocksWork A B := by
  let e := epsilonGridExpr ε
  have hSize : e.size=5 := rfl
  have hLeaves : e.leavesFit (B+3) := by
    refine ⟨?_,?_,hε.mono (by omega)⟩
    · change RationalHeight (BinaryRational.ofRat (1/4)).value (B+3)
      rw [BinaryRational.ofRat_value]
      exact (rationalHeight_one.div (rationalHeight_natCast 4 2 (by decide))).mono (by omega)
    · change RationalHeight (BinaryRational.ofRat 1).value (B+3)
      rw [BinaryRational.ofRat_value]
      exact rationalHeight_one.mono (by omega)
  have hEval := e.evaluate_work 5 (B+3) hLeaves (by rw [hSize])
  rw [hSize] at hEval
  have hHeight : RationalHeight e.evaluate.1.value (5*(B+4)) := by
    rw [CalibrationBinaryExpr.evaluate_value]
    simpa [hSize,Nat.add_assoc] using e.value_height (B+3) hLeaves
  have hGrid := countedBinaryPublicGrid_work A (5*(B+4)) e.evaluate.1 hHeight
  unfold countedEpsilonBlocks epsilonBlocksWork
  change e.evaluate.2+(countedBinaryPublicGrid A e.evaluate.1).2+5≤_
  omega

/-- The ceiling computation has polynomial bit work in the input height,
with the absolute sample constant fixed before epsilon. -/
theorem epsilonBlocksWork_polynomial (A : ℕ) :
    HasPolynomialWorkBound (fun B : ℕ => B+1) (epsilonBlocksWork A) := by
  let N := fun B : ℕ => B+1
  have hN : ∀ B,0<N B := by intro B; dsimp [N]; omega
  have hB : HasPolynomialWorkBound N (fun B => B) :=
    (HasPolynomialWorkBound.size N).of_le (fun _ => by dsimp [N]; omega)
  have hc (c : ℕ) : HasPolynomialWorkBound N (fun _ => c) := HasPolynomialWorkBound.const N c
  have addP {f g : ℕ → ℕ} (hf : HasPolynomialWorkBound N f) (hg : HasPolynomialWorkBound N g) :
      HasPolynomialWorkBound N (fun B => f B+g B) := HasPolynomialWorkBound.add hN hf hg
  have hUnit {f : ℕ → ℕ} (hf : HasPolynomialWorkBound N f) :
      HasPolynomialWorkBound N (fun B => CalibrationBinaryExpr.workUnit 5 (f B)) := by
    simpa only [CalibrationBinaryExpr.workUnit] using
      addP ((hc 3600).mul ((addP ((hc 5).mul (addP hf (hc 1))) (hc 2)).pow 3)) (hc 1)
  have hX : HasPolynomialWorkBound N (fun B => A+5*(B+4)+2) :=
    addP (addP (hc A) ((hc 5).mul (addP hB (hc 4)))) (hc 2)
  have hGrid : HasPolynomialWorkBound N (fun B => binaryPublicGridWork (A+5*(B+4)+2)) := by
    simpa only [binaryPublicGridWork] using
      addP (addP (addP ((hc 6).mul (addP hX (hc 2))) ((hc 5).mul (hUnit hX)))
        ((hc 60).mul ((addP ((hc 5).mul (addP hX (hc 1))) (hc 3)).pow 2))) (hc 3)
  exact addP (addP ((hc 5).mul (hUnit (addP hB (hc 3)))) hGrid) (hc 5)

/-- The executable ceiling gives the same feasible budget as the statistical theorem. -/
theorem exists_counted_epsilon_budget :
    ∃ A : ℕ,0<A ∧ ∀ ε : BinaryRational,(ε.value:ℝ)∈Set.Ioo (0:ℝ) 1 →
      FeasibleBudget (ε.value:ℝ) (sampleBudget (countedEpsilonBlocks A ε).1) ∧
      (sampleBudget (countedEpsilonBlocks A ε).1:ℝ)≤(3*((A:ℝ)+1))/(ε.value:ℝ) := by
  obtain ⟨A,hA,hUpper⟩ := finiteBit_epsilon_sample_upper
  refine ⟨A,hA,?_⟩
  intro ε hε
  rw [countedEpsilonBlocks_value]
  exact hUpper (ε.value:ℝ) hε

end ProphetSecretary.Statistics.SharedPilot
