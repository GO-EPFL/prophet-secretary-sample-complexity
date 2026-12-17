import ProphetSecretary.Statistics.ScalarKeyWork
import ProphetSecretary.Statistics.ScalarPlannerValueMap

/-! # Exact ordered-field interpretation of the independent-key program -/

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ} {K L : Type*} [Field K] [Field L] [LinearOrder K] [LinearOrder L]
variable (f : K →+* L) (hf : StrictMono f)
include hf

lemma countedKeyMembership_valueMap (p coin : Fin n → K) (l : List (Fin n)) :
    countedKeyMembership (fun i => f (p i)) (fun i => f (coin i)) l=countedKeyMembership p coin l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have he : (f (coin i)≤4*f (p i)/(1+4*f (p i))) ↔coin i≤4*p i/(1+4*p i) := by
      rw [show (4*f (p i)/(1+4*f (p i)))=f (4*p i/(1+4*p i)) by simp [map_ofNat],hf.le_iff_le]
    simp only [countedKeyMembership,ih,he]

lemma countedKeyWinner_valueMap (key : Fin n → K) (l : List (Fin n)) :
    countedKeyWinner (fun i => f (key i)) l=countedKeyWinner key l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [countedKeyWinner,ih,hf.le_iff_le]

lemma countedKeyPredecessors_valueMap (key : Fin n → K) (i : Fin n) (l : List (Fin n)) :
    countedKeyPredecessors (fun j => f (key j)) i l=countedKeyPredecessors key i l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [countedKeyPredecessors,ih,hf.lt_iff_lt]

lemma countedIndependentKeySampler_valueMap (p : Fin n → K) (l : List (Fin n))
    (s : (Fin n → K) × (Fin n → K)) :
    countedIndependentKeySampler (fun i => f (p i)) l (fun i => f (s.1 i),fun i => f (s.2 i))=
      (plannerListOutputMap f (countedIndependentKeySampler p l s).1,
       (countedIndependentKeySampler p l s).2) := by
  simp only [countedIndependentKeySampler,countedKeyMembership_valueMap f hf,
    countedKeyWinner_valueMap f hf,countedKeyPredecessors_valueMap f hf]
  split <;> simp only [plannerListOutputMap,map_zero]

lemma countedScalarKeyEstimate_valueMap (rows : Vector (List K) n) (p : Fin n → K)
    (r : ℕ) (x : ScalarPlannerListState n K) (t : SixSampleTree ((Fin n → K) × (Fin n → K)) r) :
    f ((countedScalarKeyRecursion rows p).sixEstimate r x t).1=
      ((countedScalarKeyRecursion (plannerRowsValueMap f rows) (fun i => f (p i))).sixEstimate r
        (scalarPlannerStateValueMap f x) (sixSampleTreeMap
          (fun s => (fun i => f (s.1 i),fun i => f (s.2 i))) r t)).1 := by
  rw [CountedPlannerRecursion.sixEstimate_value,CountedPlannerRecursion.sixEstimate_value]
  apply sixSampleEstimate_valueMap f (countedScalarKeyRecursion rows p).toRecursion
    (countedScalarKeyRecursion (plannerRowsValueMap f rows) (fun i => f (p i))).toRecursion
    (scalarPlannerStateValueMap f)
    (fun s : (Fin n → K) × (Fin n → K) => (fun i => f (s.1 i),fun i => f (s.2 i))) (fun _ => True)
  · intro z _
    simp only [countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
      countedScalarPlannerFrame_valueMap f hf,scalarPlannerFrameValueMap]
  · intro z _
    simp only [countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
      countedScalarPlannerFrame_valueMap f hf,scalarPlannerFrameValueMap]
  · intro z _
    simp only [countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
      countedScalarPlannerFrame_valueMap f hf,scalarPlannerFrameValueMap]
  · intro z _ s
    simp only [countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
      countedScalarPlannerFrame_valueMap f hf,countedIndependentKeySampler_valueMap f hf]
    change scalarPlannerStateValueMap f (countedScalarPlannerChild (countedScalarPlannerFrame p z).1
      (countedIndependentKeySampler p (countedScalarPlannerFrame p z).1.active s).1).1=
      (countedScalarPlannerChild (scalarPlannerFrameValueMap f (countedScalarPlannerFrame p z).1)
        (plannerListOutputMap f (countedIndependentKeySampler p (countedScalarPlannerFrame p z).1.active s).1)).1
    exact (countedScalarPlannerChild_valueMap f hf _ _).symm
  · intros; trivial
  · intro z _ s a
    simp only [countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
      countedScalarPlannerFrame_valueMap f hf,countedIndependentKeySampler_valueMap f hf,scalarPlannerFrameValueMap]
    have hm' : f (max (0:K) a)=max (f 0) (f a) := hf.monotone.map_max
    have hm : max (0:L) (f a)=f (max (0:K) a) := by
      simpa only [map_zero] using hm'.symm
    rw [hm,countedScalarPlannerPayoff_valueMap f hf]
  · trivial

end ProphetSecretary.Statistics
