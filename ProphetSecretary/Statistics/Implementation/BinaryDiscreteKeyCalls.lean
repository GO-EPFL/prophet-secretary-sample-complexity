import ProphetSecretary.Statistics.BinaryKeyPlannerGuarantee
import ProphetSecretary.Statistics.BinaryKeyQueryHeight
import ProphetSecretary.Statistics.BinaryFairBankCall
import ProphetSecretary.Statistics.CalibratedKeyFairSchedule
import ProphetSecretary.Statistics.Implementation.FairCallSchedule
import ProphetSecretary.Statistics.KeyCalibrationQueryExecution

/-! # Measured binary independent-key calls for the discrete learner -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Model

variable {n m : ℕ}

theorem FairCallSchedule.realConfidence (s : FairCallSchedule) :
    ∃ j : ℕ,(1/4:ℝ)^j≤(s.failure:ℝ) := by
  obtain ⟨j,hj⟩ := s.confidence
  exact ⟨j,(quarter_pow_le_ratCast s.failure j).mpr hj⟩

abbrev FairCallSchedule.KeySeed (s : FairCallSchedule) (n : ℕ) :=
  Fin (confidenceCopyCount (s.failure:ℝ) s.realConfidence) →
    SixSampleTree (IndependentKeyFairSeed n s.bits) s.level

noncomputable def FairCallSchedule.rationalKeySeed (s : FairCallSchedule) (seed : s.KeySeed n) :
    Fin (confidenceCopyCount s.failure s.confidence) → SixSampleTree (IndependentKeyFairSeed n s.bits) s.level :=
  fun j => seed (Fin.cast (confidenceCopyCount_ratCast s.failure s.confidence s.realConfidence).symm j)

noncomputable def countedBinaryDiscreteKeyCall (s : FairCallSchedule)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : s.KeySeed n) : BinaryRational × ℕ :=
  let l := countedPredicateFilter (fun i => i∈A) (List.finRange n)
  let rows := countedBinaryCalibrationRows q
  let out := countedBinaryKeyQueryAtLevel rows.1 (l.1,u,z) s.bits s.level
    (countedConfidenceLevel s.failure s.confidence).1 (s.rationalKeySeed seed)
  (out.value,out.work+rows.2+l.2+3)

noncomputable def countedRationalDiscreteKeyCall (s : FairCallSchedule)
    (q : Fin n → Fin m → ℚ) (A : Finset (Fin n)) (u z : ℚ)
    (seed : s.KeySeed n) : ℚ × ℕ :=
  let l := countedPredicateFilter (fun i => i∈A) (List.finRange n)
  let out := countedRationalKeyFairQueryAtLevel (calibrationStoredRows q) (l.1,u,z) s.level
    s.failure s.confidence s.bits (s.rationalKeySeed seed)
  (out.value,out.work+l.2+6*(n+1)*(m+1)+3)

lemma countedBinaryDiscreteKeyCall_value (s : FairCallSchedule)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : s.KeySeed n) :
    (countedBinaryDiscreteKeyCall s q A u z seed).1.value=
      (countedRationalDiscreteKeyCall s (fun i l => (q i l).value) A u.value z.value seed).1 := by
  unfold countedBinaryDiscreteKeyCall countedRationalDiscreteKeyCall
  rw [countedBinaryKeyQueryAtLevel_value,countedBinaryCalibrationRows_value]
  rfl

lemma countedRationalDiscreteKeyCall_real_value (s : FairCallSchedule)
    (q : Fin n → Fin m → ℚ) (A : Finset (Fin n)) (u z : ℚ) (seed : s.KeySeed n) :
    ((countedRationalDiscreteKeyCall s q A u z seed).1:ℝ)=
      (scalarKeyFairQuery (scalarPlannerClampRows (fun i l => (q i l:ℝ))) s.bits (A,((u:ℝ),(z:ℝ))) s.level
        (s.failure:ℝ) s.realConfidence seed).value := by
  let l := (List.finRange n).filter (fun i => decide (i∈A))
  have hvalid : scalarKeyValid (l,(u,z)) := by
    have hv := keyCalibrationListState_valid A (u:ℝ) (z:ℝ)
    exact hv
  have h := countedRationalKeyFairQueryAtLevel_value (fun i l => max (0:ℚ) (min 1 (q i l))) (l,(u,z)) hvalid s.level s.failure
    s.confidence s.realConfidence s.bits (s.rationalKeySeed seed)
  have hSeed : (fun j => s.rationalKeySeed seed
      (Fin.cast (confidenceCopyCount_ratCast s.failure s.confidence s.realConfidence) j))=seed := by
    funext j
    apply congrArg seed
    apply Fin.ext
    rfl
  have hState : scalarPlannerListInterpret (scalarPlannerStateRatCast (l,(u,z)))=(A,((u:ℝ),(z:ℝ))) := by
    exact calibrationListState_interpret A (u:ℝ) (z:ℝ)
  rw [hSeed,hState] at h
  have hClamp : (fun i l => ((max (0:ℚ) (min 1 (q i l)):ℚ):ℝ))=scalarPlannerClampRows (fun i l => (q i l:ℝ)) := by
    funext i l
    simp only [scalarPlannerClampRows,plannerUnit,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
  rw [hClamp] at h
  simpa only [countedRationalDiscreteKeyCall,countedPredicateFilter_value,l,calibrationStoredRows,scalarPlannerClampRows] using h

lemma countedBinaryDiscreteKeyCall_real_value (s : FairCallSchedule)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : s.KeySeed n) :
    (((countedBinaryDiscreteKeyCall s q A u z seed).1.value:ℚ):ℝ)=
      (scalarKeyFairQuery (scalarPlannerClampRows (fun i l => ((q i l).value:ℝ))) s.bits
        (A,((u.value:ℝ),(z.value:ℝ))) s.level (s.failure:ℝ) s.realConfidence seed).value := by
  rw [countedBinaryDiscreteKeyCall_value]
  exact countedRationalDiscreteKeyCall_real_value s _ A _ _ seed

def binaryDiscreteKeyCallWork (s : FairCallSchedule) (n m Y M U Z : ℕ) : ℕ :=
  binaryKeyQueryWorkBound n m Y M U Z s.bits s.level (countedConfidenceLevel s.failure s.confidence).1+
    binaryCalibrationRowsWorkBound n m Y+1+3*n+3

lemma countedBinaryDiscreteKeyCall_work (s : FairCallSchedule)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : s.KeySeed n) (Y M U Z : ℕ) (hm : m≤2^M)
    (hy : ∀ i l,RationalHeight (q i l).value Y)
    (hu : RationalHeight u.value U) (hz : RationalHeight z.value Z) (hZ : 2≤Z) :
    (countedBinaryDiscreteKeyCall s q A u z seed).2≤binaryDiscreteKeyCallWork s n m Y M U Z := by
  let l := countedPredicateFilter (fun i => i∈A) (List.finRange n)
  have hl : l.1.Nodup := by
    rw [show l.1=(List.finRange n).filter (fun i => decide (i∈A)) from countedPredicateFilter_value _ _]
    exact (List.nodup_finRange n).filter _
  have hW : l.2≤1+3*n := by
    simpa only [l,List.length_finRange] using countedPredicateFilter_work (fun i => i∈A) (List.finRange n)
  have hRows : ∀ i,((countedBinaryCalibrationRows q).1.get i).length≤m := by
    intro i
    rw [countedBinaryCalibrationRows_get,List.length_ofFn]
  have hRowH : ∀ i v,v∈(countedBinaryCalibrationRows q).1.get i → RationalHeight v.value Y := by
    intro i v hv
    rw [countedBinaryCalibrationRows_get] at hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    rw [countedBinaryClamp_value,BinaryRational.max_value,BinaryRational.min_value,BinaryRational.zero_value,BinaryRational.one_value]
    have h0 := rationalHeight_zero.mono (Nat.zero_le Y)
    have h1 := rationalHeight_one.mono (Nat.zero_le Y)
    simpa only [max_self] using h0.max (h1.min (hy i j))
  have hw := countedBinaryKeyQueryAtLevel_work (countedBinaryCalibrationRows q).1 (l.1,u,z) s.bits s.level
    (countedConfidenceLevel s.failure s.confidence).1 s.level m Y M U Z (s.rationalKeySeed seed)
    le_rfl hm hRows hRowH hl hu hz hZ
  have hCl := countedBinaryCalibrationRows_work q Y hy
  change _+(countedBinaryCalibrationRows q).2+l.2+3≤_
  dsimp only [l] at hw hW ⊢
  unfold binaryDiscreteKeyCallWork
  omega

lemma countedBinaryDiscreteKeyCall_height (s : FairCallSchedule)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : s.KeySeed n) (Y M U Z : ℕ) (hm : m≤2^M)
    (hy : ∀ i l,RationalHeight (q i l).value Y)
    (hu : RationalHeight u.value U) (hz : RationalHeight z.value Z) (hZ : 2≤Z) :
    RationalHeight (countedBinaryDiscreteKeyCall s q A u z seed).1.value
      (binaryKeyQueryValueHeight n m Y M U Z s.bits s.level) := by
  have hRows : ∀ i,((countedBinaryCalibrationRows q).1.get i).length≤m := by
    intro i
    rw [countedBinaryCalibrationRows_get,List.length_ofFn]
  have hRowH : ∀ i v,v∈(countedBinaryCalibrationRows q).1.get i → RationalHeight v.value Y := by
    intro i v hv
    rw [countedBinaryCalibrationRows_get] at hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    rw [countedBinaryClamp_value,BinaryRational.max_value,BinaryRational.min_value,BinaryRational.zero_value,BinaryRational.one_value]
    have h0 := rationalHeight_zero.mono (Nat.zero_le Y)
    have h1 := rationalHeight_one.mono (Nat.zero_le Y)
    simpa only [max_self] using h0.max (h1.min (hy i j))
  apply countedBinaryKeyQueryAtLevel_height _ _ s.bits s.level _ s.level m Y M U Z _ le_rfl hm hRows hRowH
    _ hu hz hZ
  rw [countedPredicateFilter_value]
  exact (List.nodup_finRange n).filter _

noncomputable def publicDiscreteKeySchedule (n m : ℕ) [NeZero m] (h p : ℚ)
    (hh : (h:ℝ)∈Ioo (0:ℝ) 1) (hp : (p:ℝ)∈Ioo (0:ℝ) 1) : FairCallSchedule where
  bits := keyPublicFairPrecision n m (h:ℝ) hh
  level := keyPublicFairLevel m (h:ℝ)
  accuracy := h
  failure := p
  confidence := (exists_quarter_pow_le_ratCast p).mp (exists_confidence_level hp.1 hp.2)

lemma countedBinaryPublicDiscreteKeyCall_real_value [NeZero m] (h p : ℚ)
    (hh : (h:ℝ)∈Ioo (0:ℝ) 1) (hp : (p:ℝ)∈Ioo (0:ℝ) 1)
    (q : Fin n → Fin m → BinaryRational) (A : Finset (Fin n)) (u z : BinaryRational)
    (seed : PublicCalibrationKeyFairSeed n m (h:ℝ) (p:ℝ) hh hp) :
    (((countedBinaryDiscreteKeyCall (publicDiscreteKeySchedule n m h p hh hp) q A u z seed).1.value:ℚ):ℝ)=
      publicCalibrationKeyFairCall (h:ℝ) (p:ℝ) hh hp (fun i l => ((q i l).value:ℝ)) A
        (u.value:ℝ) (z.value:ℝ) seed := by
  exact countedBinaryDiscreteKeyCall_real_value (publicDiscreteKeySchedule n m h p hh hp) q A u z seed

lemma countedRationalPublicDiscreteKeyCall_real_value [NeZero m] (h p : ℚ)
    (hh : (h:ℝ)∈Ioo (0:ℝ) 1) (hp : (p:ℝ)∈Ioo (0:ℝ) 1)
    (q : Fin n → Fin m → ℚ) (A : Finset (Fin n)) (u z : ℚ)
    (seed : PublicCalibrationKeyFairSeed n m (h:ℝ) (p:ℝ) hh hp) :
    ((countedRationalDiscreteKeyCall (publicDiscreteKeySchedule n m h p hh hp) q A u z seed).1:ℝ)=
      publicCalibrationKeyFairCall (h:ℝ) (p:ℝ) hh hp (fun i l => (q i l:ℝ)) A (u:ℝ) (z:ℝ) seed := by
  exact countedRationalDiscreteKeyCall_real_value (publicDiscreteKeySchedule n m h p hh hp) q A u z seed

end ProphetSecretary.Statistics.Calibration
