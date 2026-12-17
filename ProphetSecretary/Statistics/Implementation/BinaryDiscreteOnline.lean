import ProphetSecretary.Statistics.Implementation.BinaryDiscretePreparation
import ProphetSecretary.Statistics.BinaryCalibrationOnline
import ProphetSecretary.Statistics.Implementation.DiscreteOnlineExecution
import ProphetSecretary.Statistics.RationalCalibrationLoops

/-!
# Cached binary online decisions for discrete calibration

The online calculation reads the stored active identities, coefficient table
and selected index. It uses the current timestamp, observed history and fresh
continuation query seeds. Future clocks are absent from its inputs.
-/
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Model
variable {n m J : ℕ} {TSeed PSeed Obs : Type}

def countedBinaryDiscreteDecision
    (estimate : (Fin n→Fin m→CalibrationBinary)→Finset (Fin n)→CalibrationBinary→CalibrationBinary→PSeed→CalibrationBinary×ℕ)
    (prep : BinaryDiscretePreparation n m J) (t x : CalibrationBinary)
    (hist : Fin n→Option Obs) (i : Fin n) (r : PolicyQueryArray n J PSeed) : Bool×ℕ :=
  countedBinaryOnlineCalibration (binaryDiscreteCoefficient prep.coefficients)
    (estimate prep.rows) prep.active false prep.selected t x hist i r

/-- The active-set premise describes cached data; the actual preparation
satisfies it by `countedBinaryDiscretePreparation_active`. -/
lemma countedBinaryDiscreteDecision_value
    (estimate : (Fin n→Fin m→CalibrationBinary)→Finset (Fin n)→CalibrationBinary→CalibrationBinary→PSeed→CalibrationBinary×ℕ)
    (estimateQ : (Fin n→Fin m→ℚ)→Finset (Fin n)→ℚ→ℚ→PSeed→ℚ×ℕ)
    (he : ∀ a A u z s,(estimate a A u z s).1.value=
      (estimateQ (fun i l => (a i l).value) A u.value z.value s).1)
    (prep : BinaryDiscretePreparation n m J)
    (hActive : prep.active=Finset.univ.filter (fun i : Fin n =>
      (List.finRange m).any (fun l => decide (0<(prep.rows i l).value))=true))
    (t x : CalibrationBinary) (hist : Fin n→Option Obs) (i : Fin n) (r : PolicyQueryArray n J PSeed) :
    (countedBinaryDiscreteDecision estimate prep t x hist i r).1=
      (countedOnlineCalibrationDecision (fun k => (binaryDiscreteCoefficient prep.coefficients k).value)
        (estimateQ (fun i l => (prep.rows i l).value)) (fun i l => (prep.rows i l).value)
        false prep.selected t.value x.value hist i r).1 :=
  countedBinaryOnlineCalibration_value _ _ _ (he prep.rows) _ _ _ _ _ _ _ _ _
    (binaryCalibrationActive_online hActive hist i)

lemma countedBinaryPreparedDiscreteDecision_value (lo hi : CalibrationBinary)
    (target : (Fin n→Fin m→CalibrationBinary)→CalibrationBinary→TSeed→CalibrationBinary×ℕ)
    (estimate : (Fin n→Fin m→CalibrationBinary)→Finset (Fin n)→CalibrationBinary→CalibrationBinary→PSeed→CalibrationBinary×ℕ)
    (estimateQ : (Fin n→Fin m→ℚ)→Finset (Fin n)→ℚ→ℚ→PSeed→ℚ×ℕ)
    (he : ∀ a A u z s,(estimate a A u z s).1.value=
      (estimateQ (fun i l => (a i l).value) A u.value z.value s).1)
    (q : Fin n→Fin m→CalibrationBinary) (rT : Fin (J+1)→TSeed)
    (profile : Fin m→CalibrationRankProfile n J CalibrationBinary PSeed) (coin : Fin m→CalibrationBinary)
    (t x : CalibrationBinary) (hist : Fin n→Option Obs) (i : Fin n) (r : PolicyQueryArray n J PSeed) :
    let prep := countedBinaryDiscretePreparation lo hi target estimate q rT profile coin
    (countedBinaryDiscreteDecision estimate prep t x hist i r).1=
      (countedOnlineCalibrationDecision (storedCalibrationCoefficient J lo.value hi.value)
        (estimateQ (fun i l => (prep.rows i l).value)) (fun i l => (prep.rows i l).value)
        false prep.selected t.value x.value hist i r).1 := by
  let prep := countedBinaryDiscretePreparation lo hi target estimate q rT profile coin
  have hA := countedBinaryDiscretePreparation_active lo hi target estimate q rT profile coin
  have h := countedBinaryDiscreteDecision_value estimate estimateQ he prep hA t x hist i r
  have hc : prep.coefficients=(countedBinaryDiscreteCoefficients J lo hi).1 := rfl
  simp_rw [hc,countedBinaryDiscreteCoefficients_value] at h
  exact h

/-- Per-arrival hard bit-work bound. The query premise applies only to
queries actually made through the selected coefficient. -/
theorem countedBinaryDiscreteDecision_work
    (estimate : (Fin n→Fin m→CalibrationBinary)→Finset (Fin n)→CalibrationBinary→CalibrationBinary→PSeed→CalibrationBinary×ℕ)
    (prep : BinaryDiscretePreparation n m J) (t x : CalibrationBinary)
    (hist : Fin n→Option Obs) (i : Fin n) (r : PolicyQueryArray n J PSeed)
    (B E W : ℕ) (ht : RationalHeight t.value B) (hx : RationalHeight x.value B)
    (hz : RationalHeight (binaryDiscreteCoefficient prep.coefficients prep.selected.val).value B)
    (h : ∀ l,l≤prep.selected.val →
      let a := estimate prep.rows (prep.active.filter (fun a => a≠i ∧ (hist a).isNone=true))
        (binaryRemainingHorizon t).evaluate.1 (binaryDiscreteCoefficient prep.coefficients l)
        (r (onlineQueryRank hist i,coefficientIndex J l))
      RationalHeight a.1.value E ∧ a.2≤W) :
    (countedBinaryDiscreteDecision estimate prep t x hist i r).2≤binaryCalibrationOnlineWork n J B E W :=
  countedBinaryOnlineCalibration_work _ _ _ _ _ _ _ _ _ _ _ _ _ ht hx hz h

lemma countedDiscreteOnlineRankDecision_value (lo hi : ℝ)
    (estimate : Reservoir n m→Finset (Fin n)→ℝ→ℝ→PSeed→ℝ×ℕ)
    (q : Reservoir n m) (j : Fin (J+1)) (s : Fin n→ℝ) (k i : Fin n)
    (x : ℝ) (H : RankHistory n) (r : PolicyQueryArray n J PSeed) :
    (countedOnlineCalibrationDecision (familyCoefficient lo hi J)
      (estimate (calibratedReservoir q)) (calibratedReservoir q) false j (s k) x H i r).1=
      (preparedDiscretePolicy lo hi (fun q A u z b => (estimate q A u z b).1) (q,j)).clockToRank.decide
        (s,r) k i x H := by
  let F := fun p : Fin n×ℝ => (s p.1,p.2)
  let H' : History n := fun l => (H l).map F
  let prep : CountedDiscretePreparation ℝ n m J := ⟨calibratedReservoir q,j,0⟩
  have h := countedArithmeticDiscreteDecision_value lo hi estimate q j prep rfl rfl (s k) x H' i r
  change _=(preparedDiscretePolicy lo hi (fun q A u z b => (estimate q A u z b).1) (q,j)).decide r (s k) i x H'
  rw [←h]
  unfold countedArithmeticDiscreteDecision countedOnlineCalibrationDecision
  rw [onlineContinuationSet_map (calibratedReservoir q) H F i,onlineQueryRank_map H F i]

/-- Rational-to-real interpretation of a cached binary decision, including
rank histories with zero-valued observed identities. -/
theorem countedBinaryDiscreteDecision_real_value
    (estimate : (Fin n→Fin m→CalibrationBinary)→Finset (Fin n)→CalibrationBinary→CalibrationBinary→PSeed→CalibrationBinary×ℕ)
    (estimateQ : (Fin n→Fin m→ℚ)→Finset (Fin n)→ℚ→ℚ→PSeed→ℚ×ℕ)
    (he : ∀ a A u z b,(estimate a A u z b).1.value=
      (estimateQ (fun i l => (a i l).value) A u.value z.value b).1)
    (estimateR : Reservoir n m→Finset (Fin n)→ℝ→ℝ→PSeed→ℝ×ℕ)
    (hR : ∀ a A u z b,((estimateQ a A u z b).1:ℝ)=
      (estimateR (calibrationRowsCast a) A (u:ℝ) (z:ℝ) b).1)
    (prep : BinaryDiscretePreparation n m J)
    (hActive : prep.active=Finset.univ.filter (fun i : Fin n =>
      (List.finRange m).any (fun l => decide (0<(prep.rows i l).value))=true))
    (lo hi : ℝ) (q : Reservoir n m)
    (hRows : calibrationRowsCast (fun i l => (prep.rows i l).value)=calibratedReservoir q)
    (hCoeff : ∀ l,((binaryDiscreteCoefficient prep.coefficients l).value:ℝ)=familyCoefficient lo hi J l)
    (t x : CalibrationBinary) (s : Fin n→ℝ) (k i : Fin n) (ht : (t.value:ℝ)=s k)
    (H : RankHistory n) (r : PolicyQueryArray n J PSeed) :
    (countedBinaryDiscreteDecision estimate prep t x H i r).1=
      (preparedDiscretePolicy lo hi (fun q A u z b => (estimateR q A u z b).1) (q,prep.selected)).clockToRank.decide
        (s,r) k i (x.value:ℝ) H := by
  rw [countedBinaryDiscreteDecision_value estimate estimateQ he prep hActive]
  have h := countedOnlineCalibrationDecision_ratCast
    (fun l => (binaryDiscreteCoefficient prep.coefficients l).value)
    (estimateQ (fun i l => (prep.rows i l).value))
    (estimateR (calibrationRowsCast (fun i l => (prep.rows i l).value)))
    (hR _) (fun i l => (prep.rows i l).value) false prep.selected t.value x.value H i r
  simp_rw [hCoeff] at h
  rw [hRows,ht] at h
  exact h.trans (countedDiscreteOnlineRankDecision_value lo hi estimateR q prep.selected s k i (x.value:ℝ) H r)

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis
variable {α : Type*} {N : α→ℕ}

lemma binaryDiscreteOnlineWork_polynomial (hN : ∀ x,0<N x)
    {n J B E W : α→ℕ} (hn : HasPolynomialWorkBound N n)
    (hJ : HasPolynomialWorkBound N J) (hB : HasPolynomialWorkBound N B)
    (hE : HasPolynomialWorkBound N E) (hW : HasPolynomialWorkBound N W) :
    HasPolynomialWorkBound N (fun x => binaryCalibrationOnlineWork (n x) (J x) (B x) (E x) (W x)) := by
  let c := HasPolynomialWorkBound.const N
  let add {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    HasPolynomialWorkBound.add hN hF hG
  let mul := @HasPolynomialWorkBound.mul α N
  let A := mul (c 11) (add (add hB hE) (c 1))
  let op {F : α→ℕ} (hF : HasPolynomialWorkBound N F) :=
    mul (c 3600) (HasPolynomialWorkBound.pow (add hF (c 2)) 3)
  let cmp := add (mul (c 6800) (HasPolynomialWorkBound.pow (add A (c 2)) 3)) (c 2)
  let unit := add (op (mul (c 7) (add hB (c 1)))) (c 1)
  exact add (add (add (add (add (mul (c 3) cmp) (mul hn (c 4))) (mul (c 7) unit))
    (mul (add hJ (c 1)) (add (add hW (op hE)) (c 2)))) (mul (c 2) (op A))) (c 13)

end ProphetSecretary.Statistics.Calibration
