import ProphetSecretary.Statistics.Implementation.RealFairDiscreteResources
import ProphetSecretary.Statistics.Implementation.BinaryDiscreteRuntime

/-! # Cold real-arithmetic execution with measured public caches

The measured initializer supplies the actual grid, precision and recursion
integers. Only the observations use unrestricted real arithmetic. The online
state stores the current-policy cache and never receives a future arrival.
-/
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model
variable {n m J : ℕ}

noncomputable def referenceRealKeyCache (s : FairCallSchedule) : BinaryDiscreteKeyCache s :=
  ⟨s.bits,s.level,(countedConfidenceLevel s.failure s.confidence).1,rfl,rfl,rfl⟩

lemma countedRealCachedFairCall_cache_eq (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s)
    (q : Reservoir n m) (A : Finset (Fin n)) (u z : ℝ) (seed : s.KeySeed n) :
    countedRealCachedFairCall s c q A u z seed=countedRealCachedFairCall s (referenceRealKeyCache s) q A u z seed := by
  rcases c with ⟨b,R,a,hb,hr,ha⟩
  cases hb
  cases hr
  cases ha
  rfl

private lemma realCachedCall_function (s : FairCallSchedule) (c : BinaryDiscreteKeyCache s) :
    countedRealCachedFairCall (n:=n) (m:=m) s c=countedRealCachedFairCall s (referenceRealKeyCache s) := by
  funext q A u z seed
  exact countedRealCachedFairCall_cache_eq s c q A u z seed

lemma countedRealFairLearnerPrepare_cache_eq (T P : FairCallSchedule) (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (lo hi cutoff : ℝ) (b : ℕ) (y : Reservoir n (2*m))
    (bits : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    countedRealFairLearnerPrepare T P cT cP lo hi cutoff b y bits=
      countedRealFairLearnerPrepare T P (referenceRealKeyCache T) (referenceRealKeyCache P) lo hi cutoff b y bits := by
  unfold countedRealFairLearnerPrepare
  rw [realCachedCall_function T cT,realCachedCall_function P cP]

lemma countedRealFairLearnerDecision_cache_eq (P : FairCallSchedule) (cP : BinaryDiscreteKeyCache P) (lo hi : ℝ)
    (s : RealFairLearnerState n m J P) (k i : Fin n) (x : ℝ) (H : RankHistory n) :
    countedRealFairLearnerDecision P cP lo hi s k i x H=
      countedRealFairLearnerDecision P (referenceRealKeyCache P) lo hi s k i x H := by
  unfold countedRealFairLearnerDecision
  rw [realCachedCall_function P cP]

private noncomputable def countedRealNat : ℕ → ℝ × ℕ
  | 0 => (0,1)
  | k+1 => let q := countedRealNat k; (q.1+1,q.2+2)

private lemma countedRealNat_value (k : ℕ) : (countedRealNat k).1=(k:ℝ) := by
  induction k <;> simp_all [countedRealNat,Nat.cast_add,Nat.cast_one]
private lemma countedRealNat_work (k : ℕ) : (countedRealNat k).2=2*k+1 := by
  induction k <;> simp_all [countedRealNat]; omega

noncomputable def countedRealCountCutoff (m : ℕ) : ℝ × ℕ :=
  let q := countedRealNat (4*(m-1).bits.length)
  (q.1,q.2+4*((m-1).bits.length+1)+4)

lemma countedRealCountCutoff_value (m : ℕ) : (countedRealCountCutoff m).1=calibratedCountCutoff m := by
  simp only [countedRealCountCutoff,countedRealNat_value,calibrationClog_eq_width,Nat.cast_mul,Nat.cast_ofNat,calibratedCountCutoff]

lemma countedRealCountCutoff_work (m : ℕ) : (countedRealCountCutoff m).2≤12*m+9 := by
  have hLen : (m-1).bits.length≤m := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (Nat.sub_le m 1).trans_lt (Nat.lt_two_pow_self (n:=m))
  simp only [countedRealCountCutoff,countedRealNat_work]
  omega

private def unitPointBits (b : ℕ) : Fin b → Bool := fun i => Decidable.decide (i.val=0)

noncomputable def countedRealFixedCoefficients : (ℝ × ℝ) × ℕ :=
  let lo := countedRealDyadic 67 (unitPointBits 67)
  let hi := countedRealDyadic 2 (unitPointBits 2)
  ((lo.1,hi.1),lo.2+hi.2+3)

lemma countedRealFixedCoefficients_value (x : DiscreteExecutionParameters) :
    (countedRealFixedCoefficients).1=((x.loRat:ℝ),(1/4:ℝ)) := by
  have h67 : (fairBitsIndex 67 (unitPointBits 67)).val=1 := by decide
  have h2 : (fairBitsIndex 2 (unitPointBits 2)).val=1 := by decide
  simp only [countedRealFixedCoefficients,countedRealDyadic_value,countedDyadicUniform,
    countedFairBitsIndex_value,gridPoint,h67,h2,DiscreteExecutionParameters.loRat]
  norm_num

lemma countedRealFixedCoefficients_work : countedRealFixedCoefficients.2≤1000 := by
  norm_num [countedRealFixedCoefficients,countedRealDyadic_work]

structure RealFairRuntimeState (n m : ℕ) (P : FairCallSchedule) where
  grid : ℕ
  policyCache : BinaryDiscreteKeyCache P
  lo : ℝ
  hi : ℝ
  body : RealFairLearnerState n m grid P
  work : ℕ

noncomputable def countedRealRuntimePrepare (x : DiscreteExecutionParameters) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    RealFairRuntimeState x.n x.m x.policySchedule :=
  let q := countedBinaryDiscreteStartup x.n x.m
  let hs := countedBinaryDiscreteStartup_schedules x
  let cT := BinaryDiscreteKeyCache.ofSearch x.targetSchedule q.target hs.2.1 hs.1 hs.2.2.1
  let cP := BinaryDiscreteKeyCache.ofSearch x.policySchedule q.policy hs.2.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2
  let coefficients := countedRealFixedCoefficients
  let cutoff := countedRealCountCutoff x.m
  let rawBits := discreteBitsCast (countedBinaryDiscreteStartup_grid x).symm
    (countedBinaryDiscreteStartup_clockBits x).symm bits
  let a := countedRealFairLearnerPrepare (J:=q.grid) x.targetSchedule x.policySchedule cT cP
    coefficients.1.1 coefficients.1.2 cutoff.1 q.clockBits y rawBits
  ⟨q.grid,cP,coefficients.1.1,coefficients.1.2,a,q.work+coefficients.2+cutoff.2+a.work+12⟩

noncomputable def countedRealRuntimeDecision (P : FairCallSchedule) (a : RealFairRuntimeState n m P)
    (k i : Fin n) (offer : ℝ) (H : RankHistory n) : Bool×ℕ :=
  countedRealFairLearnerDecision P a.policyCache a.lo a.hi a.body k i offer H

private lemma realMetadata_pack_eq (T P : FairCallSchedule)
    (cT : BinaryDiscreteKeyCache T) (cP : BinaryDiscreteKeyCache P)
    (Ja ba J₀ b₀ : ℕ) (hJ : Ja=J₀) (hb : ba=b₀)
    (lo hi cutoff lo₀ hi₀ cutoff₀ : ℝ) (hl : lo=lo₀) (hh : hi=hi₀) (hc : cutoff=cutoff₀)
    (y : Reservoir n (2*m)) (bits : DiscreteCalibrationBits n m J₀ b₀ (T.KeySeed n) (P.KeySeed n)) :
    (⟨Ja,countedRealFairLearnerPrepare (J:=Ja) T P cT cP lo hi cutoff ba y (discreteBitsCast hJ.symm hb.symm bits)⟩ :
      (j : ℕ) × RealFairLearnerState n m j P)=
    ⟨J₀,countedRealFairLearnerPrepare T P (referenceRealKeyCache T) (referenceRealKeyCache P) lo₀ hi₀ cutoff₀ b₀ y bits⟩ := by
  cases hJ
  cases hb
  cases hl
  cases hh
  cases hc
  simp only [discreteBitsCast,countedRealFairLearnerPrepare_cache_eq]

lemma countedRealRuntimePrepare_pack_eq (x : DiscreteExecutionParameters) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    let a := countedRealRuntimePrepare x y bits
    (⟨a.grid,a.body⟩ : (j : ℕ) × RealFairLearnerState x.n x.m j x.policySchedule)=
    ⟨x.grid,countedRealFairLearnerPrepare x.targetSchedule x.policySchedule
      (referenceRealKeyCache x.targetSchedule) (referenceRealKeyCache x.policySchedule)
      (x.loRat:ℝ) (1/4) (calibratedCountCutoff x.m) x.clockBits y bits⟩ := by
  let q := countedBinaryDiscreteStartup x.n x.m
  let hs := countedBinaryDiscreteStartup_schedules x
  let cT := BinaryDiscreteKeyCache.ofSearch x.targetSchedule q.target hs.2.1 hs.1 hs.2.2.1
  let cP := BinaryDiscreteKeyCache.ofSearch x.policySchedule q.policy hs.2.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2
  exact realMetadata_pack_eq x.targetSchedule x.policySchedule cT cP q.grid q.clockBits x.grid x.clockBits
    (countedBinaryDiscreteStartup_grid x) (countedBinaryDiscreteStartup_clockBits x)
    countedRealFixedCoefficients.1.1 countedRealFixedCoefficients.1.2 (countedRealCountCutoff x.m).1
    (x.loRat:ℝ) (1/4) (calibratedCountCutoff x.m)
    (congrArg Prod.fst (countedRealFixedCoefficients_value x))
    (congrArg Prod.snd (countedRealFixedCoefficients_value x)) (countedRealCountCutoff_value x.m) y bits

lemma countedRealRuntimeDecision_eq (x : DiscreteExecutionParameters) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    countedRealRuntimeDecision x.policySchedule (countedRealRuntimePrepare x y bits) k i offer H=
      countedRealFairLearnerDecision x.policySchedule (referenceRealKeyCache x.policySchedule) (x.loRat:ℝ) (1/4)
        (countedRealFairLearnerPrepare x.targetSchedule x.policySchedule (referenceRealKeyCache x.targetSchedule)
          (referenceRealKeyCache x.policySchedule) (x.loRat:ℝ) (1/4) (calibratedCountCutoff x.m) x.clockBits y bits)
        k i offer H := by
  let a := countedRealRuntimePrepare x y bits
  have h := congrArg (fun p : (j : ℕ) × RealFairLearnerState x.n x.m j x.policySchedule =>
    countedRealFairLearnerDecision x.policySchedule a.policyCache a.lo a.hi p.2 k i offer H)
    (countedRealRuntimePrepare_pack_eq x y bits)
  have hLo : a.lo=(x.loRat:ℝ) := congrArg Prod.fst (countedRealFixedCoefficients_value x)
  have hHi : a.hi=(1/4:ℝ) := congrArg Prod.snd (countedRealFixedCoefficients_value x)
  rw [hLo,hHi] at h
  change countedRealFairLearnerDecision x.policySchedule a.policyCache a.lo a.hi a.body k i offer H=_
  rw [hLo,hHi]
  exact h.trans (countedRealFairLearnerDecision_cache_eq x.policySchedule a.policyCache _ _ _ k i offer H)

lemma countedRealRuntimeDecision_value (x : DiscreteExecutionParameters) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    (countedRealRuntimeDecision x.policySchedule (countedRealRuntimePrepare x y bits) k i offer H).1=
      (rankDiscreteSamplePolicy (x.loRat:ℝ) (1/4)
        (fun q z seed => realDiscreteKeyCall x.targetSchedule q Finset.univ 1 z seed) (realDiscreteKeyCall x.policySchedule)).decide
        (y,interpretDiscreteCalibrationBits x.clockBits bits) k i offer H := by
  rw [countedRealRuntimeDecision_eq]
  exact countedRealFairLearnerDecision_value x.targetSchedule x.policySchedule _ _ _ _ _ rfl _ y bits k i offer H

lemma countedRealRuntimePrepare_work_eq (x : DiscreteExecutionParameters) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    (countedRealRuntimePrepare x y bits).work=(countedBinaryDiscreteStartup x.n x.m).work+
      countedRealFixedCoefficients.2+(countedRealCountCutoff x.m).2+
      (countedRealFairLearnerPrepare x.targetSchedule x.policySchedule (referenceRealKeyCache x.targetSchedule)
        (referenceRealKeyCache x.policySchedule) (x.loRat:ℝ) (1/4) (calibratedCountCutoff x.m) x.clockBits y bits).work+12 := by
  have h := congrArg (fun p : (j : ℕ) × RealFairLearnerState x.n x.m j x.policySchedule => p.2.work)
    (countedRealRuntimePrepare_pack_eq x y bits)
  exact congrArg (fun w => (countedBinaryDiscreteStartup x.n x.m).work+
    countedRealFixedCoefficients.2+(countedRealCountCutoff x.m).2+w+12) h

lemma countedRealRuntimeDecision_work (x : DiscreteExecutionParameters) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (k i : Fin x.n) (offer : ℝ) (H : RankHistory x.n) :
    (countedRealRuntimeDecision x.policySchedule (countedRealRuntimePrepare x y bits) k i offer H).2≤x.realOnlineBudget := by
  rw [countedRealRuntimeDecision_eq]
  have h := countedRealFairLearnerDecision_work x.policySchedule (referenceRealKeyCache x.policySchedule)
    (x.loRat:ℝ) (1/4)
    (countedRealFairLearnerPrepare x.targetSchedule x.policySchedule (referenceRealKeyCache x.targetSchedule)
      (referenceRealKeyCache x.policySchedule) (x.loRat:ℝ) (1/4) (calibratedCountCutoff x.m) x.clockBits y bits)
    k i offer H
  simp only [(referenceRealKeyCache x.policySchedule).level_spec,(referenceRealKeyCache x.policySchedule).precision_spec,
    (referenceRealKeyCache x.policySchedule).realCopies] at h
  exact h

lemma countedRealRuntimePrepare_work (x : DiscreteExecutionParameters) (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n)) :
    (countedRealRuntimePrepare x y bits).work≤(countedBinaryDiscreteStartup x.n x.m).work+1000+(12*x.m+9)+x.realPreparationBudget+12 := by
  rw [countedRealRuntimePrepare_work_eq]
  have h := countedRealFairLearnerPrepare_work x.targetSchedule x.policySchedule
    (referenceRealKeyCache x.targetSchedule) (referenceRealKeyCache x.policySchedule)
    (x.loRat:ℝ) (1/4) (calibratedCountCutoff x.m) x.clockBits y bits
  simp only [(referenceRealKeyCache x.targetSchedule).level_spec,(referenceRealKeyCache x.targetSchedule).precision_spec,
    (referenceRealKeyCache x.targetSchedule).realCopies,(referenceRealKeyCache x.policySchedule).level_spec,
    (referenceRealKeyCache x.policySchedule).precision_spec,(referenceRealKeyCache x.policySchedule).realCopies] at h
  change _≤x.realPreparationBudget at h
  have hC := countedRealFixedCoefficients_work
  have hCut := countedRealCountCutoff_work x.m
  omega

/-- Cold public setup, finite-bit decoding, real sample preparation and all
current actions have one uniform polynomial bound. No observation needs a
finite rational encoding or a height bound. -/
theorem real_runtime_polynomial_hard_resources : ∃ C d : ℕ,∀ (x : DiscreteExecutionParameters)
    (y : Reservoir x.n (2*x.m))
    (bits : DiscreteCalibrationBits x.n x.m x.grid x.clockBits (x.targetSchedule.KeySeed x.n) (x.policySchedule.KeySeed x.n))
    (rank identity : Fin x.n → Fin x.n) (offers : Fin x.n → ℝ) (histories : Fin x.n → RankHistory x.n),
    let a := countedRealRuntimePrepare x y bits
    a.work+(∑ j : Fin x.n,(countedRealRuntimeDecision x.policySchedule a
      (rank j) (identity j) (offers j) (histories j)).2)+
      discreteKeyBits x.targetSchedule x.policySchedule x.clockBits bits≤C*x.size^d := by
  let N := DiscreteExecutionParameters.size
  have hPos := DiscreteExecutionParameters.size_pos
  have hSize := HasPolynomialWorkBound.size N
  have hm : HasPolynomialWorkBound N (fun x => x.m) := hSize.of_le (fun x => by unfold N DiscreteExecutionParameters.size; omega)
  have hCut : HasPolynomialWorkBound N (fun x => 12*x.m+9) :=
    HasPolynomialWorkBound.add hPos (HasPolynomialWorkBound.mul (HasPolynomialWorkBound.const N 12) hm) (HasPolynomialWorkBound.const N 9)
  have hPoly := HasPolynomialWorkBound.add hPos
    (HasPolynomialWorkBound.add hPos (HasPolynomialWorkBound.add hPos
      (HasPolynomialWorkBound.add hPos countedBinaryDiscreteStartup_work_polynomial
        (HasPolynomialWorkBound.const N 1000)) hCut)
      (HasPolynomialWorkBound.add hPos DiscreteExecutionParameters.real_resources_polynomial.1
        DiscreteExecutionParameters.real_resources_polynomial.2)) (HasPolynomialWorkBound.const N 12)
  obtain ⟨C,d,h⟩ := hPoly
  refine ⟨C,d,?_⟩
  intro x y bits rank identity offers histories
  dsimp only
  rw [countedRealRuntimePrepare_work_eq]
  simp_rw [countedRealRuntimeDecision_eq]
  have hRun := DiscreteExecutionParameters.real_execution_work x
    (referenceRealKeyCache x.targetSchedule) (referenceRealKeyCache x.policySchedule)
    (x.loRat:ℝ) (1/4) (calibratedCountCutoff x.m) y bits rank identity offers histories
  have hBits : discreteKeyBits x.targetSchedule x.policySchedule x.clockBits bits≤x.realBitBudget :=
    discreteKeyBits_le x.targetSchedule x.policySchedule x.clockBits bits
  have hCutW := countedRealCountCutoff_work x.m
  have hCoeff := countedRealFixedCoefficients_work
  have hBound := h x
  dsimp only [N] at hBound
  omega

end ProphetSecretary.Statistics.Calibration
