import ProphetSecretary.Statistics.Implementation.RealFairDiscreteExecution
import ProphetSecretary.Statistics.Implementation.DiscreteExecutionParameters
import ProphetSecretary.Statistics.Implementation.BinaryDiscretePublicInputs

/-! # Polynomial hard work of the real-arithmetic fair-bit learner

The public parameter bounds close every recursion, precision and copy count.
The resource statement quantifies over arbitrary real sample and offer arrays;
no encoding-width assumption is imposed on them.
-/
open scoped BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

lemma BinaryDiscreteKeyCache.realCopies (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s) :
    2*c.halfCopies+1=confidenceCopyCount (s.failure:ℝ) s.realConfidence := by
  rw [c.halfCopies_spec]
  exact (confidenceCopyCount_ratCast s.failure s.confidence s.realConfidence).symm

section Polynomial
variable {α : Type*} {N n m J b R C WT WP : α→ℕ}
private lemma addPoly (hN : ∀ x,0<N x) {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :
    HasPolynomialWorkBound N (fun x => F x+G x) := HasPolynomialWorkBound.add hN hF hG
local infixl:65 " +ₚ " => addPoly (by assumption)
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

lemma realFairCallWorkBound_polynomial (hN : ∀ x,0<N x) (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hb : HasPolynomialWorkBound N b) (hC : HasPolynomialWorkBound N C)
    (hR : HasPolynomialWorkBound N (fun x => 13^(R x))) :
    HasPolynomialWorkBound N (fun x => realFairCallWorkBound (n x) (m x) (R x) (b x) (C x)) := by
  let c := HasPolynomialWorkBound.const N
  have hPrimitive := c 200 *ₚ (hn +ₚ hm +ₚ c 1) +ₚ c 1
  simpa only [realFairCallWorkBound,scalarKeyPrimitiveBound] using
    (c 26 *ₚ (hn +ₚ c 1) *ₚ (hm +ₚ c 1)) +ₚ (c 40 *ₚ (hn +ₚ c 1)) +ₚ
      (hC *ₚ (c 100 *ₚ hPrimitive *ₚ hR +ₚ c 3)) +ₚ (c 10 *ₚ (hC +ₚ c 1) ^ₚ 2) +ₚ c 8 +ₚ
      (hC *ₚ (c 40 *ₚ (hn +ₚ c 1) *ₚ (hb +ₚ c 1) +ₚ c 40) *ₚ hR) +ₚ (c 4 *ₚ (hn +ₚ c 1))

lemma realDiscreteInputsWork_polynomial (hN : ∀ x,0<N x) (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hb : HasPolynomialWorkBound N b) :
    HasPolynomialWorkBound N (fun x => realDiscreteInputsWork (n x) (m x) (b x)) := by
  let c := HasPolynomialWorkBound.const N
  have hClock : HasPolynomialWorkBound N (fun x => realClockPairWork (n x) (b x)) := by
    simpa only [realClockPairWork,rankClockGridWork] using
      (hn *ₚ (c 8 *ₚ hb +ₚ c 11) +ₚ c 3) +ₚ (c 28 *ₚ (hn +ₚ c 1) ^ₚ 2) +ₚ
        (hn *ₚ (c 10 *ₚ hb +ₚ c 6)) +ₚ c 3
  simpa only [realDiscreteInputsWork] using hm *ₚ (hClock +ₚ (c 10 *ₚ hb +ₚ c 9) +ₚ c 6) +ₚ
    hClock +ₚ c 4 *ₚ hm +ₚ c 10

lemma discretePreparationWorkBound_polynomial (hN : ∀ x,0<N x) (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hJ : HasPolynomialWorkBound N J) (hWT : HasPolynomialWorkBound N WT) (hWP : HasPolynomialWorkBound N WP) :
    HasPolynomialWorkBound N (fun x => discretePreparationWorkBound (n x) (m x) (J x) (WT x) (WP x)) := by
  let c := HasPolynomialWorkBound.const N
  have hRow := hn *ₚ (hn *ₚ (hm +ₚ c 2) +ₚ c 7 +ₚ (hJ +ₚ c 1) *ₚ (hWP +ₚ c 2)) +ₚ
    (hJ +ₚ c 1) *ₚ (c 12 *ₚ hn +ₚ c 3) +ₚ c 7 *ₚ (hJ +ₚ c 1) +ₚ c 8
  simpa only [discretePreparationWorkBound] using
    c 20 *ₚ (hn +ₚ c 1) *ₚ (hm +ₚ c 1) +ₚ c 100 *ₚ (hn +ₚ c 1) ^ₚ 2 *ₚ (hm +ₚ c 1) ^ₚ 2 +ₚ
      (hJ +ₚ c 1) *ₚ (hWT +ₚ c 11) +ₚ c 3 +ₚ hm *ₚ hRow +ₚ
      (c 8 *ₚ (hm +ₚ c 1) ^ₚ 2 +ₚ c 4 *ₚ hm +ₚ c 7) +ₚ
      c 8 *ₚ (hn +ₚ c 1) *ₚ (hm +ₚ c 1) +ₚ c 4 *ₚ (hJ +ₚ c 1) +ₚ c 10
end Polynomial

namespace DiscreteExecutionParameters

noncomputable def realPreparationBudget (x : DiscreteExecutionParameters) : ℕ :=
  realFairLearnerPreparationWork x.n x.m x.grid x.clockBits
    x.targetSchedule.level x.targetSchedule.bits
      (confidenceCopyCount (x.targetSchedule.failure:ℝ) x.targetSchedule.realConfidence)
    x.policySchedule.level x.policySchedule.bits
      (confidenceCopyCount (x.policySchedule.failure:ℝ) x.policySchedule.realConfidence)

noncomputable def realOnlineBudget (x : DiscreteExecutionParameters) : ℕ :=
  realFairLearnerOnlineWork x.n x.m x.grid x.policySchedule.level x.policySchedule.bits
    (confidenceCopyCount (x.policySchedule.failure:ℝ) x.policySchedule.realConfidence)

noncomputable def realExecutionBudget (x : DiscreteExecutionParameters) : ℕ :=x.realPreparationBudget+x.n*x.realOnlineBudget
noncomputable def realBitBudget (x : DiscreteExecutionParameters) : ℕ :=
  discreteKeyBitBudget x.targetSchedule x.policySchedule x.n x.m x.grid x.clockBits

lemma real_resources_polynomial : HasPolynomialWorkBound size realExecutionBudget ∧ HasPolynomialWorkBound size realBitBudget := by
  let c := HasPolynomialWorkBound.const size
  let add {F G : DiscreteExecutionParameters→ℕ} (hF : HasPolynomialWorkBound size F) (hG : HasPolynomialWorkBound size G) :=
    HasPolynomialWorkBound.add size_pos hF hG
  let mul := @HasPolynomialWorkBound.mul DiscreteExecutionParameters size
  have hs := HasPolynomialWorkBound.size size
  have hn : HasPolynomialWorkBound size (fun x => x.n) := hs.of_le (fun x => by unfold size; omega)
  have hm : HasPolynomialWorkBound size (fun x => x.m) := hs.of_le (fun x => by unfold size; omega)
  have hJ : HasPolynomialWorkBound size grid := hs.of_le (fun x => (grid_le x).trans (by unfold size; omega))
  have hT := realFairCallWorkBound_polynomial size_pos hn hm (schedule_bits_polynomial true)
    (schedule_copies_polynomial true) (schedule_level_polynomial true)
  have hP := realFairCallWorkBound_polynomial size_pos hn hm (schedule_bits_polynomial false)
    (schedule_copies_polynomial false) (schedule_level_polynomial false)
  have hDecode := realDiscreteInputsWork_polynomial size_pos hn hm clockBits_polynomial
  have hPrep := discretePreparationWorkBound_polynomial size_pos hn hm hJ hT hP
  have hPrepare : HasPolynomialWorkBound size realPreparationBudget :=
    add (add (add hDecode hPrep) (mul (mul (c 6) (add hn (c 1))) (add hm (c 1)))) (c 5)
  have hOnline : HasPolynomialWorkBound size realOnlineBudget :=
    add (add (mul hn (add hm (c 4))) (c 10)) (mul (add hJ (c 1)) (add hP (c 2)))
  refine ⟨add hPrepare (mul hn hOnline),?_⟩
  exact discreteKeyBitBudget_polynomial size_pos hn hm hJ clockBits_polynomial
    (schedule_bits_polynomial true) (schedule_bits_polynomial false)
    (schedule_copies_polynomial true) (schedule_copies_polynomial false)
    (schedule_level_polynomial true) (schedule_level_polynomial false)

lemma real_execution_work (x : DiscreteExecutionParameters)
    (cT : BinaryDiscreteKeyCache x.targetSchedule) (cP : BinaryDiscreteKeyCache x.policySchedule)
    (lo hi cutoff : ℝ) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → ℝ) (histories : Fin x.n → RankHistory x.n) :
    let a := countedRealFairLearnerPrepare x.targetSchedule x.policySchedule cT cP lo hi cutoff x.clockBits y bits
    a.work+(∑ j : Fin x.n,(countedRealFairLearnerDecision x.policySchedule cP lo hi a
      (rank j) (identity j) (offers j) (histories j)).2)≤x.realExecutionBudget := by
  dsimp only
  have hPrep := countedRealFairLearnerPrepare_work x.targetSchedule x.policySchedule cT cP lo hi cutoff x.clockBits y bits
  have hEach (j : Fin x.n) := countedRealFairLearnerDecision_work x.policySchedule cP lo hi
    (countedRealFairLearnerPrepare x.targetSchedule x.policySchedule cT cP lo hi cutoff x.clockBits y bits)
    (rank j) (identity j) (offers j) (histories j)
  simp only [cT.level_spec,cT.precision_spec,cT.realCopies,cP.level_spec,cP.precision_spec,cP.realCopies] at hPrep hEach
  have hSum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hEach j)
  simpa only [realExecutionBudget,realPreparationBudget,realOnlineBudget,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using Nat.add_le_add hPrep hSum

/-- Arbitrary real observations have a uniform polynomial hard bound.
The caches are exact measured public parameters, with no callback-cost premise. -/
theorem real_polynomial_hard_resources : ∃ C d : ℕ,∀ (x : DiscreteExecutionParameters)
    (cT : BinaryDiscreteKeyCache x.targetSchedule) (cP : BinaryDiscreteKeyCache x.policySchedule)
    (lo hi cutoff : ℝ) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → ℝ) (histories : Fin x.n → RankHistory x.n),
    let a := countedRealFairLearnerPrepare x.targetSchedule x.policySchedule cT cP lo hi cutoff x.clockBits y bits
    a.work+(∑ j : Fin x.n,(countedRealFairLearnerDecision x.policySchedule cP lo hi a
      (rank j) (identity j) (offers j) (histories j)).2)+
      discreteKeyBits x.targetSchedule x.policySchedule x.clockBits bits≤C*x.size^d := by
  have hPoly := HasPolynomialWorkBound.add size_pos real_resources_polynomial.1 real_resources_polynomial.2
  obtain ⟨C,d,h⟩ := hPoly
  refine ⟨C,d,?_⟩
  intro x cT cP lo hi cutoff y bits rank identity offers histories
  have hW := real_execution_work x cT cP lo hi cutoff y bits rank identity offers histories
  have hB := discreteKeyBits_le x.targetSchedule x.policySchedule x.clockBits bits
  exact (Nat.add_le_add hW hB).trans (h x)

end DiscreteExecutionParameters
end ProphetSecretary.Statistics.Calibration
