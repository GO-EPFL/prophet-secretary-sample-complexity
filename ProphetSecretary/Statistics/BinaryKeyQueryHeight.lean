import ProphetSecretary.Statistics.BinaryKeyQuery

/-! # Output bit height of the independent-key median query -/

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ}

lemma countedBinaryKeyQueryAtLevel_height (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (b r a R m Y M U Z : ℕ)
    (seed : Fin (2*a+1) → SixSampleTree (IndependentKeyFairSeed n b) r)
    (hr : r≤R) (hm : m≤2^M) (hRows : ∀ i, (rows.get i).length≤m)
    (hy : ∀ i v,v∈rows.get i → RationalHeight v.value Y)
    (hx : x.1.Nodup) (hu : RationalHeight x.2.1.value U) (hz : RationalHeight x.2.2.value Z) (hZ : 2≤Z) :
    RationalHeight (countedBinaryKeyQueryAtLevel rows x b r a seed).value.value
      (binaryKeyQueryValueHeight n m Y M U Z b R) := by
  let V := binaryKeyQueryValueHeight n m Y M U Z b R
  let E := binaryKeyEmpiricalValueHeight n m Y M (2*M) U Z b R
  let W := n*(2*M+3)
  let p := plannerProbabilityRead (countedBinaryPlannerProbabilities rows).1
  let f := (countedBinaryPlannerFrame p x).1
  have hp (i : Fin n) : RationalHeight (p i).value (2*M) := by
    have he : p i=(countedBinaryRowProbability (rows.get i)).1 := by
      simp [p,plannerProbabilityRead,countedBinaryPlannerProbabilities,Vector.get]
    rw [he]
    exact countedBinaryRowProbability_height (rows.get i) M ((hRows i).trans hm)
  have hf := countedScalarPlannerFrame_height (fun i => (p i).value) (2*M) U Z hp
    (scalarPlannerStateValueMap BinaryRational.value x) hx hu hz hZ
  have hMap := countedScalarPlannerFrame_valueMap BinaryRational.valueHom BinaryRational.value_strictMono p x
  change (countedScalarPlannerFrame (fun i => (p i).value) (scalarPlannerStateValueMap BinaryRational.value x)).1=_ at hMap
  dsimp only at hf
  rw [hMap,←countedBinaryPlannerFrame_value] at hf
  have hβ : RationalHeight f.weight.value W := hf.2.2.1
  let call := countedBinaryKeySinglePrepared rows p f.weight x b r
  have hCall (t : SixSampleTree (IndependentKeyFairSeed n b) r) : RationalHeight (call t).1.value V := by
    have ha : RationalHeight ((binaryKeyEmpiricalRecursion rows p b).canonicalSixEstimate r x t).1.value E := by
      rw [CountedPlannerRecursion.canonicalSixEstimate_value]
      exact binaryKeyEmpiricalRecursion_height rows p m Y M (2*M) U Z b R r hr hm hRows hy hp hZ x hx
        (hu.mono (by omega)) hz t
    change RationalHeight (BinaryRational.countedOperation .mul f.weight
      ((binaryKeyEmpiricalRecursion rows p b).canonicalSixEstimate r x t).1).1.value V
    rw [BinaryRational.countedOperation_value]
    change RationalHeight (BinaryRational.mul _ _).value V
    rw [BinaryRational.mul_value]
    exact (hβ.mul ha).mono (by dsimp [V,binaryKeyQueryValueHeight,W,E]; omega)
  change RationalHeight (if f.active.isEmpty then _ else _ : MedianCopiesResult BinaryRational).value.value V
  by_cases he : f.active.isEmpty=true
  · rw [if_pos he]
    change RationalHeight f.emptyValue.value V
    exact hf.2.2.2.1.mono (by dsimp [V,binaryKeyQueryValueHeight]; omega)
  · rw [if_neg he]
    change RationalHeight (countedBinaryClamp 0 5 (countedBinaryMedianCopies a call seed).value).1.value V
    rw [countedBinaryClamp_value,BinaryRational.max_value,BinaryRational.min_value]
    have hMed : RationalHeight (countedBinaryMedianCopies a call seed).value.value V := by
      rw [countedBinaryMedianCopies_value]
      let l := List.insertionSort (fun a b : BinaryRational => b≤a) (List.ofFn (fun i => (call (seed i)).1))
      have hL : sortedMedian a (fun i => (call (seed i)).1)∈l := List.get_mem _ _
      rw [show l=List.insertionSort (fun a b : BinaryRational => b≤a)
        (List.ofFn (fun i => (call (seed i)).1)) from rfl,List.mem_insertionSort] at hL
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hL
      rw [←hi]
      exact hCall (seed i)
    have h0 : RationalHeight (0:BinaryRational).value V := by
      rw [BinaryRational.zero_value]; exact rationalHeight_zero.mono (Nat.zero_le _)
    have h5 : RationalHeight (5:BinaryRational).value V := by
      rw [show (5:BinaryRational).value=(5:ℚ) from BinaryRational.ofRat_value 5]
      exact rationalHeight_five.mono (by dsimp [V,binaryKeyQueryValueHeight]; omega)
    simpa only [max_self] using h0.max (h5.min hMed)

end ProphetSecretary.Statistics
