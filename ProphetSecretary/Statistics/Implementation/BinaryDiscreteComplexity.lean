import ProphetSecretary.Statistics.Implementation.BinaryDiscreteLearnerExecution
import ProphetSecretary.Statistics.Implementation.DiscreteExecutionParameters
import ProphetSecretary.Statistics.Implementation.BinaryDiscretePublicInputs

/-! # Polynomial resources for the fixed public discrete learner -/

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability

namespace DiscreteExecutionParameters

noncomputable def coefficientHeight (x : DiscreteExecutionParameters) : ℕ :=x.grid+68

noncomputable def onlineWidth (x : DiscreteExecutionParameters) : ℕ :=x.Y+x.clockBits+9*(x.coefficientHeight+1)+2

noncomputable def preparationWork (x : DiscreteExecutionParameters) : ℕ :=
  discreteInputDecodeWork x.n x.m x.clockBits+
    binaryDiscreteKeyPrepareWork x.targetSchedule x.policySchedule x.n x.m x.grid x.Y x.m
      x.coefficientHeight (x.Y+x.clockBits+1)+5

noncomputable def onlineWork (x : DiscreteExecutionParameters) : ℕ :=
  binaryCalibrationOnlineWork x.n x.grid x.onlineWidth
    (binaryKeyQueryValueHeight x.n x.m x.Y x.m (7*(x.onlineWidth+1)) x.onlineWidth
      x.policySchedule.bits x.policySchedule.level)
    (binaryDiscreteKeyCallWork x.policySchedule x.n x.m x.Y x.m (7*(x.onlineWidth+1)) x.onlineWidth)+4

noncomputable def executionWork (x : DiscreteExecutionParameters) : ℕ :=x.preparationWork+x.n*x.onlineWork

noncomputable def fairBitBudget (x : DiscreteExecutionParameters) : ℕ :=
  discreteKeyBitBudget x.targetSchedule x.policySchedule x.n x.m x.grid x.clockBits

lemma coefficient_binary_heights (x : DiscreteExecutionParameters) :
    RationalHeight (BinaryRational.ofRat x.loRat).value x.coefficientHeight ∧
      RationalHeight (BinaryRational.ofRat (1/4)).value x.coefficientHeight := by
  rw [BinaryRational.ofRat_value,BinaryRational.ofRat_value]
  have hLo : RationalHeight (1/(2:ℚ)^67) 68 := by norm_num [RationalHeight]
  have hHi : RationalHeight (1/4:ℚ) 3 := by norm_num [RationalHeight]
  exact ⟨hLo.mono (by unfold coefficientHeight; omega),hHi.mono (by unfold coefficientHeight; omega)⟩

lemma preparation_work (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (hY : ∀ i l,RationalHeight (y i l).value x.Y) :
    (countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
      (BinaryRational.ofRat (1/4)) x.clockBits y bits).work≤x.preparationWork := by
  apply countedBinaryDiscreteLearnerPrepare_work _ _ _ _ _ _ _ x.Y x.m x.coefficientHeight hY
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x.m)))
    ((by unfold coefficientHeight; omega : x.grid≤x.coefficientHeight).trans
      (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x.coefficientHeight))))
    x.coefficient_binary_heights.1 x.coefficient_binary_heights.2

lemma online_work (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (hY : ∀ i l,RationalHeight (y i l).value x.Y)
    (k i : Fin x.n) (offer : BinaryRational) (H : ProphetSecretary.Model.RankHistory x.n)
    (hOffer : RationalHeight offer.value x.Y) :
    (countedBinaryDiscreteLearnerDecision x.policySchedule
      (countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
        (BinaryRational.ofRat (1/4)) x.clockBits y bits) k i offer H).2≤x.onlineWork := by
  let a := countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
    (BinaryRational.ofRat (1/4)) x.clockBits y bits
  have hRows : ∀ i l,RationalHeight (a.prepared.rows i l).value x.Y := by
    intro i l
    change RationalHeight (binaryDiscreteStoredInput (discreteFirstBlock y) i l).value x.Y
    unfold binaryDiscreteStoredInput
    split_ifs
    · exact hY _ _
    · rw [BinaryRational.zero_value]; exact rationalHeight_zero.mono (Nat.zero_le _)
  have hCoeff : ∀ l,RationalHeight (binaryDiscreteCoefficient a.prepared.coefficients l).value x.onlineWidth := by
    intro l
    have h := (countedBinaryDiscreteCoefficients_bounds x.grid (BinaryRational.ofRat x.loRat)
      (BinaryRational.ofRat (1/4)) x.coefficientHeight
      ((by unfold coefficientHeight; omega : x.grid≤x.coefficientHeight).trans
        (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x.coefficientHeight))))
      x.coefficient_binary_heights.1 x.coefficient_binary_heights.2).1 l
    exact h.mono (by unfold onlineWidth; omega)
  have hTime : RationalHeight (a.timestamps k).value x.onlineWidth :=
    (countedDecodeDiscreteCalibration_online_height x.clockBits bits k).mono (by unfold onlineWidth; omega)
  have h := countedBinaryKeyDiscreteDecision_work x.policySchedule a.prepared (a.timestamps k) offer H i a.onlineQueries
    x.Y x.m x.onlineWidth (by unfold onlineWidth; omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x.m)))
    hRows hTime (hOffer.mono (by unfold onlineWidth; omega)) hCoeff
  exact Nat.add_le_add_right h 4

private lemma dimension_polynomial : HasPolynomialWorkBound size (fun x => x.n) ∧
    HasPolynomialWorkBound size (fun x => x.m) ∧ HasPolynomialWorkBound size (fun x => x.Y) ∧
    HasPolynomialWorkBound size grid := by
  have h := HasPolynomialWorkBound.size size
  exact ⟨h.of_le (fun x => by unfold size; omega),h.of_le (fun x => by unfold size; omega),
    h.of_le (fun x => by unfold size; omega),h.of_le (fun x => (grid_le x).trans (by unfold size; omega))⟩

private lemma addPolynomial {F G : DiscreteExecutionParameters→ℕ}
    (hF : HasPolynomialWorkBound size F) (hG : HasPolynomialWorkBound size G) :
    HasPolynomialWorkBound size (fun x => F x+G x) := HasPolynomialWorkBound.add size_pos hF hG
local infixl:65 " +ₚ " => addPolynomial
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

lemma resources_polynomial : HasPolynomialWorkBound size executionWork ∧ HasPolynomialWorkBound size fairBitBudget := by
  obtain ⟨hn,hm,hY,hJ⟩ := dimension_polynomial
  let c := HasPolynomialWorkBound.const size
  have hClock := clockBits_polynomial
  have hH : HasPolynomialWorkBound size coefficientHeight := hJ +ₚ c 68
  have hC := hY +ₚ hClock +ₚ c 1
  have hbT := schedule_bits_polynomial true
  have hbP := schedule_bits_polynomial false
  have hcT := schedule_copies_polynomial true
  have hcP := schedule_copies_polynomial false
  have heT := schedule_level_polynomial true
  have heP := schedule_level_polynomial false
  have hPrep := binaryDiscreteKeyPrepareWork_polynomial size_pos hn hm hJ hY hm hH hC
    hbT hbP hcT hcP heT heP
  have hOrder : HasPolynomialWorkBound size (fun x => binaryRankOrderWorkBound x.n x.clockBits) :=
    hn *ₚ (c 110 *ₚ (hClock +ₚ c 2) ^ₚ 3 +ₚ c 3) +ₚ c 2 +ₚ
      (c 3400 *ₚ (hClock +ₚ c 2) ^ₚ 3 +ₚ c 7) *ₚ (hn +ₚ c 1) ^ₚ 2 +ₚ c 10 *ₚ (hn +ₚ c 1) ^ₚ 2
  have hDecode : HasPolynomialWorkBound size (fun x => discreteInputDecodeWork x.n x.m x.clockBits) :=
    hm *ₚ (hOrder +ₚ (c 3710 *ₚ (hClock +ₚ c 2) ^ₚ 3 +ₚ c 3) +ₚ c 6) +ₚ hOrder +ₚ c 4 *ₚ hm +ₚ c 10
  have hPrepare : HasPolynomialWorkBound size preparationWork := hDecode +ₚ hPrep +ₚ c 5
  have hB : HasPolynomialWorkBound size onlineWidth := hY +ₚ hClock +ₚ c 9 *ₚ (hH +ₚ c 1) +ₚ c 2
  have hU := c 7 *ₚ (hB +ₚ c 1)
  have hE := binaryKeyQueryValueHeight_polynomial size_pos hn hm hY hm hU hB hbP heP
  have hW := binaryDiscreteKeyCallWork_polynomial size_pos hn hm hY hm hU hB hbP hcP heP
  have hOnline : HasPolynomialWorkBound size onlineWork :=
    binaryDiscreteOnlineWork_polynomial size_pos hn hJ hB hE hW +ₚ c 4
  exact ⟨hPrepare +ₚ hn *ₚ hOnline,
    discreteKeyBitBudget_polynomial size_pos hn hm hJ hClock hbT hbP hcT hcP heT heP⟩

lemma execution_work (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (hY : ∀ i l,RationalHeight (y i l).value x.Y)
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → BinaryRational)
    (histories : Fin x.n → ProphetSecretary.Model.RankHistory x.n)
    (hOffers : ∀ j,RationalHeight (offers j).value x.Y) :
    let a := countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
      (BinaryRational.ofRat (1/4)) x.clockBits y bits
    a.work+(∑ j : Fin x.n,(countedBinaryDiscreteLearnerDecision x.policySchedule a
      (rank j) (identity j) (offers j) (histories j)).2)≤x.executionWork := by
  dsimp only
  have hp := preparation_work x y bits hY
  have hs := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
    online_work x y bits hY (rank j) (identity j) (offers j) (histories j) (hOffers j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
  exact Nat.add_le_add hp hs

/-- One coefficient and exponent bound the entire execution and all
independent bits, uniformly in the instance size and every input outcome. -/
theorem polynomial_hard_resources : ∃ C d : ℕ,∀ (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (_hY : ∀ i l,RationalHeight (y i l).value x.Y)
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → BinaryRational)
    (histories : Fin x.n → ProphetSecretary.Model.RankHistory x.n)
    (_hOffers : ∀ j,RationalHeight (offers j).value x.Y),
    let a := countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
      (BinaryRational.ofRat (1/4)) x.clockBits y bits
    a.work+(∑ j : Fin x.n,(countedBinaryDiscreteLearnerDecision x.policySchedule a
      (rank j) (identity j) (offers j) (histories j)).2)+
      discreteKeyBits x.targetSchedule x.policySchedule x.clockBits bits≤C*x.size^d := by
  obtain ⟨C,d,h⟩ := HasPolynomialWorkBound.add size_pos resources_polynomial.1 resources_polynomial.2
  refine ⟨C,d,?_⟩
  intro x y bits hY rank identity offers histories hOffers
  exact (Nat.add_le_add (execution_work x y bits hY rank identity offers histories hOffers)
    (discreteKeyBits_le _ _ _ bits)).trans (h x)

theorem polynomial_hard_resources_with_startup : ∃ C d : ℕ,∀ (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (_hY : ∀ i l,RationalHeight (y i l).value x.Y)
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → BinaryRational)
    (histories : Fin x.n → ProphetSecretary.Model.RankHistory x.n)
    (_hOffers : ∀ j,RationalHeight (offers j).value x.Y),
    let a := countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
      (BinaryRational.ofRat (1/4)) x.clockBits y bits
    (countedBinaryDiscreteStartup x.n x.m).work+a.work+
      (∑ j : Fin x.n,(countedBinaryDiscreteLearnerDecision x.policySchedule a
        (rank j) (identity j) (offers j) (histories j)).2)+
      discreteKeyBits x.targetSchedule x.policySchedule x.clockBits bits≤C*x.size^d := by
  have hPoly := HasPolynomialWorkBound.add size_pos countedBinaryDiscreteStartup_work_polynomial
    (HasPolynomialWorkBound.add size_pos resources_polynomial.1 resources_polynomial.2)
  obtain ⟨C,d,h⟩ := hPoly
  refine ⟨C,d,?_⟩
  intro x y bits hY rank identity offers histories hOffers
  have hRun := execution_work x y bits hY rank identity offers histories hOffers
  have hBits := discreteKeyBits_le x.targetSchedule x.policySchedule x.clockBits bits
  have hAll := Nat.add_le_add_left (Nat.add_le_add hRun hBits) (countedBinaryDiscreteStartup x.n x.m).work
  have hBound := h x
  dsimp only at hBound
  calc
    _ ≤ (countedBinaryDiscreteStartup x.n x.m).work+(x.executionWork+x.fairBitBudget) := by
      simpa only [Nat.add_assoc,fairBitBudget] using hAll
    _ ≤ _ := hBound

end DiscreteExecutionParameters
end ProphetSecretary.Statistics.Calibration
