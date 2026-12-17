import ProphetSecretary.Model.OuterFirstPositive
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyCache
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteComplexity

/-! # The public startup and dynamically sized cached learner -/

set_option maxHeartbeats 800000
set_option maxRecDepth 2048
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m J : ℕ}

def discreteBitsCast {J₁ J₂ b₁ b₂ : ℕ} {TSeed PSeed : Type}
    (hJ : J₁=J₂) (hb : b₁=b₂) (bits : DiscreteCalibrationBits n m J₁ b₁ TSeed PSeed) :
    DiscreteCalibrationBits n m J₂ b₂ TSeed PSeed := by
  cases hJ
  cases hb
  exact bits

structure BinaryDiscreteRuntimeState (n m : ℕ) (P : FairCallSchedule) where
  grid : ℕ
  policyCache : BinaryDiscreteKeyCache P
  body : BinaryDiscreteLearnerState n m grid P
  work : ℕ

noncomputable def countedBinaryDiscreteRuntimePrepare (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
      (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    BinaryDiscreteRuntimeState x.n x.m x.policySchedule :=
  let q := countedBinaryDiscreteStartup x.n x.m
  let hs := countedBinaryDiscreteStartup_schedules x
  let cT := BinaryDiscreteKeyCache.ofSearch x.targetSchedule q.target hs.2.1 hs.1 hs.2.2.1
  let cP := BinaryDiscreteKeyCache.ofSearch x.policySchedule q.policy hs.2.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2
  let rawBits := discreteBitsCast (countedBinaryDiscreteStartup_grid x).symm
    (countedBinaryDiscreteStartup_clockBits x).symm bits
  let a := countedBinaryDiscreteLearnerPrepareCached (J:=q.grid) x.targetSchedule x.policySchedule cT cP
    q.lo q.hi q.clockBits y rawBits
  ⟨q.grid,cP,a,q.work+a.work+12⟩

noncomputable def countedBinaryDiscreteRuntimeDecision (P : FairCallSchedule)
    (a : BinaryDiscreteRuntimeState n m P) (k i : Fin n) (x : BinaryRational) (H : RankHistory n) : Bool×ℕ :=
  countedBinaryDiscreteLearnerDecisionCached P a.policyCache a.body k i x H

private lemma cachedMetadata_pack_eq (T P : FairCallSchedule)
    (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (Ja ba J₀ b₀ : ℕ) (hJ : Ja=J₀) (hb : ba=b₀)
    (lo hi lo₀ hi₀ : BinaryRational) (hl : lo=lo₀) (hh : hi=hi₀)
    (y : Fin n → Fin (2*m) → BinaryRational)
    (bits : DiscreteCalibrationBits n m J₀ b₀ (T.KeySeed n) (P.KeySeed n)) :
    (⟨Ja,countedBinaryDiscreteLearnerPrepareCached (J:=Ja) T P cT cP lo hi ba y
      (discreteBitsCast hJ.symm hb.symm bits)⟩ : (j : ℕ) × BinaryDiscreteLearnerState n m j P)=
    ⟨J₀,countedBinaryDiscreteLearnerPrepare (J:=J₀) T P lo₀ hi₀ b₀ y bits⟩ := by
  cases hJ
  cases hb
  cases hl
  cases hh
  simp only [discreteBitsCast,countedBinaryDiscreteLearnerPrepareCached_eq]

lemma countedBinaryDiscreteRuntimePrepare_pack_eq (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
      (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    let a := countedBinaryDiscreteRuntimePrepare x y bits
    (⟨a.grid,a.body⟩ : (j : ℕ) × BinaryDiscreteLearnerState x.n x.m j x.policySchedule)=
    ⟨x.grid,countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule
      (BinaryRational.ofRat x.loRat) (BinaryRational.ofRat (1/4)) x.clockBits y bits⟩ := by
  let q := countedBinaryDiscreteStartup x.n x.m
  let hs := countedBinaryDiscreteStartup_schedules x
  let cT := BinaryDiscreteKeyCache.ofSearch x.targetSchedule q.target hs.2.1 hs.1 hs.2.2.1
  let cP := BinaryDiscreteKeyCache.ofSearch x.policySchedule q.policy hs.2.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2
  exact cachedMetadata_pack_eq x.targetSchedule x.policySchedule cT cP q.grid q.clockBits x.grid x.clockBits
    (countedBinaryDiscreteStartup_grid x) (countedBinaryDiscreteStartup_clockBits x)
    q.lo q.hi (BinaryRational.ofRat x.loRat) (BinaryRational.ofRat (1/4))
    (countedBinaryDiscreteStartup_coefficients x).1 (countedBinaryDiscreteStartup_coefficients x).2 y bits

lemma countedBinaryDiscreteRuntimeDecision_eq (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
      (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (k i : Fin x.n) (offer : BinaryRational) (H : RankHistory x.n) :
    countedBinaryDiscreteRuntimeDecision x.policySchedule (countedBinaryDiscreteRuntimePrepare x y bits) k i offer H=
      countedBinaryDiscreteLearnerDecision x.policySchedule
        (countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
          (BinaryRational.ofRat (1/4)) x.clockBits y bits) k i offer H := by
  let a := countedBinaryDiscreteRuntimePrepare x y bits
  have h := congrArg (fun p : (j : ℕ) × BinaryDiscreteLearnerState x.n x.m j x.policySchedule =>
    countedBinaryDiscreteLearnerDecisionCached x.policySchedule a.policyCache p.2 k i offer H)
    (countedBinaryDiscreteRuntimePrepare_pack_eq x y bits)
  exact h.trans (countedBinaryDiscreteLearnerDecisionCached_eq x.policySchedule a.policyCache _ k i offer H)

lemma countedBinaryDiscreteRuntimePrepare_work_eq (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
      (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    (countedBinaryDiscreteRuntimePrepare x y bits).work=
      (countedBinaryDiscreteStartup x.n x.m).work+
        (countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
          (BinaryRational.ofRat (1/4)) x.clockBits y bits).work+12 := by
  have h := congrArg (fun p : (j : ℕ) × BinaryDiscreteLearnerState x.n x.m j x.policySchedule => p.2.work)
    (countedBinaryDiscreteRuntimePrepare_pack_eq x y bits)
  exact congrArg (fun w => (countedBinaryDiscreteStartup x.n x.m).work+w+12) h

lemma countedBinaryDiscreteRuntimePrepare_grid (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
      (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    (countedBinaryDiscreteRuntimePrepare x y bits).grid=x.grid := countedBinaryDiscreteStartup_grid x

lemma countedBinaryDiscreteRuntimeDecision_value (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
      (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (k i : Fin x.n) (offer : BinaryRational) (H : RankHistory x.n) :
    (countedBinaryDiscreteRuntimeDecision x.policySchedule (countedBinaryDiscreteRuntimePrepare x y bits) k i offer H).1=
      (rankDiscreteSamplePolicy (x.loRat:ℝ) (1/4)
        (fun q z seed => realDiscreteKeyCall x.targetSchedule q Finset.univ 1 z seed)
        (realDiscreteKeyCall x.policySchedule)).decide
        ((fun i l => ((y i l).value:ℝ)),interpretDiscreteCalibrationBits x.clockBits bits)
        k i (offer.value:ℝ) H := by
  have h := congrArg Prod.fst (countedBinaryDiscreteRuntimeDecision_eq x y bits k i offer H)
  exact h.trans (by
    simpa only [BinaryRational.ofRat_value,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      countedBinaryDiscreteLearnerDecision_value x.targetSchedule x.policySchedule
        (BinaryRational.ofRat x.loRat) (BinaryRational.ofRat (1/4)) x.clockBits y bits k i offer H)

/-- The complete cold execution uses computed grid and query parameters.
The uniform coefficient and degree depend on no observation outcome. -/
theorem runtime_polynomial_hard_resources : ∃ C d : ℕ,∀ (x : DiscreteExecutionParameters)
    (y : Fin x.n → Fin (2*x.m) → BinaryRational)
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits
      (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (_hY : ∀ i l,RationalHeight (y i l).value x.Y)
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → BinaryRational)
    (histories : Fin x.n → RankHistory x.n)
    (_hOffers : ∀ j,RationalHeight (offers j).value x.Y),
    let a := countedBinaryDiscreteRuntimePrepare x y bits
    a.work+(∑ j : Fin x.n,(countedBinaryDiscreteRuntimeDecision x.policySchedule a
      (rank j) (identity j) (offers j) (histories j)).2)+
      discreteKeyBits x.targetSchedule x.policySchedule x.clockBits bits≤C*x.size^d := by
  have hPoly := HasPolynomialWorkBound.add DiscreteExecutionParameters.size_pos
    (HasPolynomialWorkBound.add DiscreteExecutionParameters.size_pos countedBinaryDiscreteStartup_work_polynomial
      (HasPolynomialWorkBound.add DiscreteExecutionParameters.size_pos
        DiscreteExecutionParameters.resources_polynomial.1 DiscreteExecutionParameters.resources_polynomial.2))
    (HasPolynomialWorkBound.const DiscreteExecutionParameters.size 12)
  obtain ⟨C,d,h⟩ := hPoly
  refine ⟨C,d,?_⟩
  intro x y bits hY rank identity offers histories hOffers
  dsimp only
  have hSum : (∑ j : Fin x.n,(countedBinaryDiscreteRuntimeDecision x.policySchedule
      (countedBinaryDiscreteRuntimePrepare x y bits) (rank j) (identity j) (offers j) (histories j)).2)=
      ∑ j : Fin x.n,(countedBinaryDiscreteLearnerDecision x.policySchedule
        (countedBinaryDiscreteLearnerPrepare x.targetSchedule x.policySchedule (BinaryRational.ofRat x.loRat)
          (BinaryRational.ofRat (1/4)) x.clockBits y bits) (rank j) (identity j) (offers j) (histories j)).2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg Prod.snd (countedBinaryDiscreteRuntimeDecision_eq x y bits (rank j) (identity j) (offers j) (histories j))
  rw [countedBinaryDiscreteRuntimePrepare_work_eq,hSum]
  have hRun := DiscreteExecutionParameters.execution_work x y bits hY rank identity offers histories hOffers
  have hBits := discreteKeyBits_le x.targetSchedule x.policySchedule x.clockBits bits
  have hAll := Nat.add_le_add_left (Nat.add_le_add hRun hBits) (countedBinaryDiscreteStartup x.n x.m).work
  have hBound := h x
  dsimp only at hBound
  calc
    _ ≤ (countedBinaryDiscreteStartup x.n x.m).work+
        (x.executionWork+x.fairBitBudget)+12 := by
      dsimp only [DiscreteExecutionParameters.fairBitBudget]
      omega
    _ ≤ _ := hBound

/-- The small-budget branch performs one binary sign comparison and
uses no training or auxiliary random words. -/
def countedBinaryFirstPositive (offer : BinaryRational) : Bool×ℕ := countedCalibrationLT 0 offer

lemma countedBinaryFirstPositive_value {Seed : Type*} {n : ℕ} (r : Seed)
    (t : ℝ) (i : Fin n) (offer : BinaryRational) (H : History n) :
    (countedBinaryFirstPositive offer).1=(firstPositiveRule Seed n).decide r t i (offer.value:ℝ) H := by
  rw [countedBinaryFirstPositive,countedCalibrationLT_value,BinaryRational.zero_value]
  by_cases h : 0<offer.value
  · have hR : (0:ℝ)<(offer.value:ℝ) := by exact_mod_cast h
    simp only [h,decide_true,firstPositiveRule,hR,if_true]
  · have hR : ¬(0:ℝ)<(offer.value:ℝ) := by exact_mod_cast h
    simp only [h,decide_false,firstPositiveRule,hR,if_false]

lemma countedBinaryFirstPositive_work (offer : BinaryRational) (B : ℕ)
    (h : RationalHeight offer.value B) : (countedBinaryFirstPositive offer).2≤calibrationComparisonWork B :=
  countedCalibrationLT_work 0 offer B (by rw [BinaryRational.zero_value]; exact rationalHeight_zero.mono (Nat.zero_le _)) h

lemma empty_binary_execution_reward {Seed : Type*} (π : RankPolicy Seed 0) (r : Seed)
    (p : Equiv.Perm (Fin 0)) (values : Fin 0→ℝ) : π.reward r p values=0 := by
  simp only [RankPolicy.reward,Finset.univ_eq_empty,Finset.sum_empty]

lemma firstPositive_resources_polynomial :
    HasPolynomialWorkBound (fun q : ℕ×ℕ => q.1+q.2+2)
      (fun q => q.1*calibrationComparisonWork q.2) := by
  let N := fun q : ℕ×ℕ => q.1+q.2+2
  have hN : ∀ q,0<N q := by intro q; unfold N; omega
  let c := HasPolynomialWorkBound.const N
  have hn : HasPolynomialWorkBound N (fun q => q.1) :=
    (HasPolynomialWorkBound.size N).of_le (fun q => by unfold N; omega)
  have hB : HasPolynomialWorkBound N (fun q => q.2) :=
    (HasPolynomialWorkBound.size N).of_le (fun q => by unfold N; omega)
  exact HasPolynomialWorkBound.mul hn (HasPolynomialWorkBound.add hN
    (HasPolynomialWorkBound.mul (c 6800) (HasPolynomialWorkBound.pow (HasPolynomialWorkBound.add hN hB (c 2)) 3)) (c 2))

end ProphetSecretary.Statistics.Calibration
