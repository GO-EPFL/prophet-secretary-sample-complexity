import ProphetSecretary.Statistics.ScalarKeyValueMap
import ProphetSecretary.Statistics.ScalarKeyWorkQuery
import ProphetSecretary.Statistics.IndependentKeyFairSeed
import ProphetSecretary.Statistics.ScalarPlannerQueryValueMap

/-! # Ordered-field interpretation of the six-sample confidence query -/

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {K L : Type*} [Field K] [Field L] [LinearOrder K] [LinearOrder L]
  [IsStrictOrderedRing K] [IsStrictOrderedRing L]
variable (f : K →+* L) (hf : StrictMono f)
include hf

omit [IsStrictOrderedRing K] [IsStrictOrderedRing L] in
private lemma keySortedMedian_valueMap_index {a b : ℕ} (h : b=a) (x : Fin (2*a+1) → K) :
    sortedMedian b (fun i => f (x (Fin.cast (congrArg (fun c => 2*c+1) h) i))) = f (sortedMedian a x) := by
  subst b
  exact sortedMedian_valueMap f hf a x

theorem countedScalarKeyQueryAtLevel_valueMap (rows : Vector (List K) n) (x : ScalarPlannerListState n K)
    (r : ℕ) (p : K) (H : ∃ j : ℕ, (1/4:K)^j≤p) (H' : ∃ j : ℕ, (1/4:L)^j≤f p)
    (s : Fin (confidenceCopyCount p H) → SixSampleTree ((Fin n → K) × (Fin n → K)) r) :
    (countedScalarKeyQueryAtLevel (plannerRowsValueMap f rows) (scalarPlannerStateValueMap f x)
      r (f p) H' (fun i => sixSampleTreeMap (keyMapSeed f) r
        (s (Fin.cast (confidenceCopies_valueMap f hf p H H') i)))).value =
      f (countedScalarKeyQueryAtLevel rows x r p H s).value := by
  let probs := plannerProbabilityRead (countedPlannerProbabilities rows).1
  let frame := (countedScalarPlannerFrame probs x).1
  have hP : plannerProbabilityRead (countedPlannerProbabilities (plannerRowsValueMap f rows)).1 =
      fun i => f (probs i) := funext (plannerProbabilityRead_valueMap f hf rows)
  have hf' : (countedScalarPlannerFrame (plannerProbabilityRead (countedPlannerProbabilities
      (plannerRowsValueMap f rows)).1) (scalarPlannerStateValueMap f x)).1 = scalarPlannerFrameValueMap f frame := by
    rw [hP,countedScalarPlannerFrame_valueMap f hf]
  have hSingle (t : SixSampleTree ((Fin n → K) × (Fin n → K)) r) :
      (countedScalarKeySinglePrepared (plannerRowsValueMap f rows) (fun i => f (probs i)) (f frame.weight)
        (scalarPlannerStateValueMap f x) r (sixSampleTreeMap (keyMapSeed f) r t)).1 =
      f (countedScalarKeySinglePrepared rows probs frame.weight x r t).1 := by
    simp only [countedScalarKeySinglePrepared,map_mul,countedScalarKeyEstimate_valueMap f hf]
    rfl
  have hClip (a : K) : f (clipFive a)=clipFive (f a) := by
    simp [clipFive,hf.monotone.map_max,hf.monotone.map_min,map_ofNat]
  unfold countedScalarKeyQueryAtLevel
  dsimp only
  by_cases h : frame.active.isEmpty = true
  · rw [hf']
    change (if frame.active.isEmpty then _ else _ : MedianCopiesResult L).value =
      f ((if frame.active.isEmpty then _ else _ : MedianCopiesResult K).value)
    simp only [h,if_true]
    rfl
  · rw [hf']
    change (if frame.active.isEmpty then _ else _ : MedianCopiesResult L).value =
      f ((if frame.active.isEmpty then _ else _ : MedianCopiesResult K).value)
    simp only [if_neg h,confidenceMedianCopies_value,hClip]
    apply congrArg clipFive
    simp only [scalarPlannerFrameValueMap,hP,hSingle]
    exact keySortedMedian_valueMap_index f hf (congrArg Prod.fst (confidenceLevel_valueMap f hf p H H'))
      (fun i => (countedScalarKeySinglePrepared rows probs frame.weight x r (s i)).1)

end ProphetSecretary.Statistics
