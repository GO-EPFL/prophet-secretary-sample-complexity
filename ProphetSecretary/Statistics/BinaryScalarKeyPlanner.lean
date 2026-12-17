import ProphetSecretary.Statistics.ScalarKeyValueMap
import ProphetSecretary.Statistics.ScalarKeyRationalHeight
import ProphetSecretary.Statistics.BinaryScalarPlanner

/-! # The independent-key scalar tree on binary rational values -/

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ}

def binaryScalarKeySeed (b : ℕ) (s : IndependentKeyFairSeed n b) : ((Fin n → BinaryRational) × (Fin n → BinaryRational)) :=
  keyMapSeed (binaryFairCoordinate b) s

lemma binaryScalarKeySeed_value (b : ℕ) (s : IndependentKeyFairSeed n b) :
    keyMapSeed BinaryRational.value (binaryScalarKeySeed b s) = (countedIndependentKeyFairSeed b s).1 := by
  simp only [binaryScalarKeySeed,countedIndependentKeyFairSeed,keyMapSeed,binaryFairCoordinate_value]

def countedBinaryScalarKeyEstimate (rows : Vector (List BinaryRational) n) (p : Fin n → BinaryRational)
    (b r : ℕ) (x : ScalarPlannerListState n BinaryRational) (t : SixSampleTree (IndependentKeyFairSeed n b) r) :
    BinaryRational × ℕ :=
  (countedScalarKeyRecursion rows p).sixEstimate r x (sixSampleTreeMap (binaryScalarKeySeed b) r t)

theorem countedBinaryScalarKeyEstimate_value (rows : Vector (List BinaryRational) n)
    (p : Fin n → BinaryRational) (b r : ℕ) (x : ScalarPlannerListState n BinaryRational)
    (t : SixSampleTree (IndependentKeyFairSeed n b) r) :
    (countedBinaryScalarKeyEstimate rows p b r x t).1.value =
      ((countedScalarKeyRecursion (plannerRowsValueMap BinaryRational.value rows) (fun i => (p i).value )).sixEstimate
        r (scalarPlannerStateValueMap BinaryRational.value x)
        (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) r t)).1 := by
  have h := countedScalarKeyEstimate_valueMap BinaryRational.valueHom BinaryRational.value_strictMono rows p r x
    (sixSampleTreeMap (binaryScalarKeySeed b) r t)
  have hs : (fun s : (Fin n → BinaryRational) × (Fin n → BinaryRational) =>
      (fun i => BinaryRational.valueHom (s.1 i),fun i => BinaryRational.valueHom (s.2 i))) ∘ binaryScalarKeySeed (n := n) b =
      fun s : IndependentKeyFairSeed n b => (countedIndependentKeyFairSeed b s).1 := funext (binaryScalarKeySeed_value b)
  rw [sixSampleTreeMap_comp,hs] at h
  exact h

theorem countedBinaryScalarKeyEstimate_width (rows : Vector (List BinaryRational) n)
    (p : Fin n → BinaryRational) (m Y P Pp U Z b r : ℕ)
    (hm : ∀ i, (rows.get i).length≤m) (hP : m≤2^P)
    (hY : ∀ i q, q∈rows.get i → RationalHeight q.value Y) (hp : ∀ i, RationalHeight (p i).value Pp)
    (hZ : 2≤Z) (x : ScalarPlannerListState n BinaryRational) (hx : x.1.Nodup)
    (hu : RationalHeight x.2.1.value U) (hz : RationalHeight x.2.2.value Z)
    (t : SixSampleTree (IndependentKeyFairSeed n b) r) :
    (countedBinaryScalarKeyEstimate rows p b r x t).1.storage.width≤
      64*(plannerPrimitiveHeight n m Y P Pp U Z b r+1)*13^r+1 := by
  apply BinaryRational.storage_width
  rw [countedBinaryScalarKeyEstimate_value]
  let q := plannerRowsValueMap BinaryRational.value rows
  have hq (i : Fin n) : q.get i = (rows.get i).map BinaryRational.value := by
    simp [q,plannerRowsValueMap,Vector.get]
  have hm' (i : Fin n) : (q.get i).length≤m := by rw [hq,List.length_map]; exact hm i
  have hY' (i : Fin n) (a : ℚ) (ha : a∈q.get i) : RationalHeight a Y := by
    rw [hq] at ha
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp ha
    exact hY i u hu'
  exact countedScalarKeyRecursion_fair_height q (fun i => (p i).value) m Y P Pp U Z b r hm' hP hY' hp hZ
    (scalarPlannerStateValueMap BinaryRational.value x) hx hu hz t

end ProphetSecretary.Statistics
