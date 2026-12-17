import ProphetSecretary.Statistics.SharedPilotFairMarkLoss
import ProphetSecretary.Statistics.BinaryNaturalExpressions
import ProphetSecretary.Statistics.BinaryFairWords
import ProphetSecretary.Analysis.MultilevelSeedTape
import ProphetSecretary.Analysis.PolynomialWorkBound

/-!
# Counted binary marks for the shared pilot

All pilot, inner-training and online marks come from one flat array of
independent fair words. The same array supplies both pilot order statistics.
The public precision reserves exactly the three training blocks and one
online observation per identity.
-/

open MeasureTheory Set
open scoped BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Analysis ProphetSecretary.Model ProphetSecretary.Probability
open ProphetSecretary.Statistics.Calibration
variable {n m : ℕ}

private def markDemandExpr (n m : ℕ) : PublicNaturalExpression :=
  let S := PublicNaturalExpression.mul (.literal n)
    (.add (.mul (.literal 3) (.literal m)) (.literal 1))
  .mul (.mul (.literal m) (.literal m)) (.mul S S)

def countedFairMarkBits (n m : ℕ) : ℕ×ℕ := (PublicNaturalExpression.ceilLog (markDemandExpr n m)).run

lemma countedFairMarkBits_value (n m : ℕ) : (countedFairMarkBits n m).1=fairMarkBits n m := by
  rw [countedFairMarkBits,PublicNaturalExpression.run_value]
  simp only [markDemandExpr,PublicNaturalExpression.value,fairMarkBits,markSlots,sampleBudget]
  congr 1
  ring

def fairMarkPrecisionWork (B : ℕ) : ℕ :=64*PublicNaturalExpression.workUnit 64 B+3*(64*(B+1))+3

lemma countedFairMarkBits_work (n m B : ℕ) (hn : n.bits.length≤B) (hm : m.bits.length≤B) (hB : 2≤B) :
    (countedFairMarkBits n m).2≤fairMarkPrecisionWork B := by
  unfold countedFairMarkBits fairMarkPrecisionWork
  apply PublicNaturalExpression.run_work _ 64 B
  · have h1 : (1:ℕ).bits.length≤B := by change 1≤B; omega
    have h3 : (3:ℕ).bits.length≤B := by change 2≤B; exact hB
    simp only [PublicNaturalExpression.leavesFit,markDemandExpr]
    exact ⟨⟨hm,hm⟩,⟨⟨hn,⟨⟨h3,hm⟩,h1⟩⟩,⟨hn,⟨⟨h3,hm⟩,h1⟩⟩⟩⟩
  · norm_num [markDemandExpr,PublicNaturalExpression.size]

lemma markSlots_eq (n m : ℕ) : markSlots n m=n*(3*m+1) := by
  unfold markSlots sampleBudget
  ring

lemma fairMarkBits_le_demand (n m : ℕ) :
    fairMarkBits n m≤m^2*(n*(3*m+1))^2 := by
  have h := clog_two_le_self (m^2*(markSlots n m)^2)
  simpa only [fairMarkBits,markSlots_eq] using h

def countedBinaryMarkDecode (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) : MarkArray n m BinaryRational×ℕ :=
  countedCanonicalFairWords b bits

lemma countedBinaryMarkDecode_value (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) (j) :
    (((countedBinaryMarkDecode b bits).1 j).value:ℝ)=fairMarkDecoder b bits j := by
  unfold countedBinaryMarkDecode
  rw [countedCanonicalFairWords_value]
  exact gridPoint_ratCast _ _

lemma countedBinaryMarkDecode_height (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) (j) :
    RationalHeight ((countedBinaryMarkDecode b bits).1 j).value b := by
  change RationalHeight ((countedCanonicalFairWords b bits).1 j).value b
  simp only [countedCanonicalFairWords,calibrationVectorGet_ofFn]
  exact countedCanonicalFairWord_height b (bits j)

lemma countedBinaryMarkDecode_work (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) :
    (countedBinaryMarkDecode b bits).2≤markSlots n m*(110*(b+2)^3+3)+2 :=
  countedCanonicalFairWords_work b bits

def binaryMarksReal (a : Marks n m BinaryRational) : Marks n m ℝ :=
  (fun r i => ((a.1 r i).value:ℝ),fun r i => ((a.2.1 r i).value:ℝ),fun i => ((a.2.2 i).value:ℝ))

def countedBinaryUnpackMarks (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) : Marks n m BinaryRational×ℕ :=
  let q := countedBinaryMarkDecode b bits
  (unpackMarks q.1,q.2+4*(markSlots n m+1))

lemma countedBinaryUnpackMarks_value (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) :
    binaryMarksReal (countedBinaryUnpackMarks b bits).1=unpackMarks (fairMarkDecoder b bits) := by
  have h : (fun j => (((countedBinaryMarkDecode b bits).1 j).value:ℝ))=fairMarkDecoder b bits :=
    funext (countedBinaryMarkDecode_value b bits)
  exact congrArg unpackMarks h

lemma countedBinaryUnpackMarks_height (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) :
    (∀ r i,RationalHeight (((countedBinaryUnpackMarks b bits).1).1 r i).value b) ∧
    (∀ r i,RationalHeight (((countedBinaryUnpackMarks b bits).1).2.1 r i).value b) ∧
    (∀ i,RationalHeight (((countedBinaryUnpackMarks b bits).1).2.2 i).value b) := by
  exact ⟨fun r i => countedBinaryMarkDecode_height b bits _,
    fun r i => countedBinaryMarkDecode_height b bits _,fun i => countedBinaryMarkDecode_height b bits _⟩

def binaryMarkDecodeWork (n m b : ℕ) : ℕ :=markSlots n m*(110*(b+2)^3+3)+2+4*(markSlots n m+1)
lemma countedBinaryUnpackMarks_work (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) :
    (countedBinaryUnpackMarks b bits).2≤binaryMarkDecodeWork n m b :=
  Nat.add_le_add_right (countedBinaryMarkDecode_work b bits) _

noncomputable def roundedMarkLaw (b : ℕ) : Measure ℝ :=
  Instance.uniformClock.map (uniformGridRound (2^b) (by positivity))
instance (b : ℕ) : IsProbabilityMeasure (roundedMarkLaw b) :=
  Measure.isProbabilityMeasure_map (measurable_uniformGridRound _ _).aemeasurable

lemma binaryMarkDecode_measurePreserving (b : ℕ) :
    MeasurePreserving (fun bits : MarkArray n m (Fin b→Bool) =>
      fun j => (((countedBinaryMarkDecode b bits).1 j).value:ℝ))
      (Measure.pi (fun _ : Fin (markSlots n m) => fairBitVectorLaw b))
      (Measure.pi (fun _ : Fin (markSlots n m) => roundedMarkLaw b)) := by
  have hOne : MeasurePreserving (fun bits : Fin b→Bool => ((countedCanonicalFairWord b bits).1.value:ℝ))
      (fairBitVectorLaw b) (roundedMarkLaw b) := by
    refine ⟨measurable_of_countable _,?_⟩
    have hFun : (fun bits : Fin b→Bool => ((countedCanonicalFairWord b bits).1.value:ℝ))=
        fun bits => ((countedDyadicUniform b bits).1:ℝ) := by
      funext bits
      simp only [countedCanonicalFairWord_value,countedDyadicUniform,countedFairBitsIndex_value,gridPoint_ratCast]
    rw [hFun]
    exact map_countedDyadicUniform b
  have h := measurePreserving_pi _ _ (fun _ : Fin (markSlots n m) => hOne)
  convert h using 1
  funext bits j
  simp only [countedBinaryMarkDecode,countedCanonicalFairWords,calibrationVectorGet_ofFn]

noncomputable def roundedMarksLaw (n m b : ℕ) : Measure (Marks n m ℝ) :=
  (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => roundedMarkLaw b))).prod
    ((Measure.pi (fun _ : Fin (2*m) => Measure.pi (fun _ : Fin n => roundedMarkLaw b))).prod
      (Measure.pi (fun _ : Fin n => roundedMarkLaw b)))

instance (n m b : ℕ) : IsProbabilityMeasure (roundedMarksLaw n m b) := by
  unfold roundedMarksLaw
  infer_instance

lemma unpackRoundedMarks_measurePreserving (n m b : ℕ) :
    MeasurePreserving (unpackMarks (n:=n) (m:=m) (K:=ℝ))
      (Measure.pi (fun _ : Fin (markSlots n m) => roundedMarkLaw b)) (roundedMarksLaw n m b) := by
  let μ := roundedMarkLaw b
  let e := markIndexEquiv n m
  have h0 := (measurePreserving_piCongrLeft (fun _ : Fin (markSlots n m) => μ) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (markSlots n m) => ℝ) e)
  have h1 := measurePreserving_sumPiEquivProdPi (fun _ : MarkIndex n m => μ)
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : (Fin n×Fin (2*m))⊕Fin n => μ)
  let P : Instance n := {
    law := fun _ => μ
    probability := fun _ => inferInstance
    nonnegative := fun _ => (ae_map_iff (measurable_uniformGridRound _ _).aemeasurable measurableSet_Ici).mpr
      (Filter.Eventually.of_forall (fun u => by
        change (0:ℝ)≤((uniformGridIndex (2^b) (by positivity) u).val:ℝ)/((2^b:ℕ):ℝ)
        positivity)) }
  have hr0 := (outerRoundCoordinates_measurePreserving P m).symm (outerRoundCoordinates n m)
  have hr1 := (outerRoundCoordinates_measurePreserving P (2*m)).symm (outerRoundCoordinates n (2*m))
  have h3 := hr0.prod (hr1.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin n => μ))))
  exact h3.comp (((MeasurePreserving.id _).prod h2).comp (h1.comp h0))

/-- All three materialized mark families have their full independent product law. -/
theorem binaryUnpackMarks_measurePreserving (b : ℕ) :
    MeasurePreserving (fun bits : MarkArray n m (Fin b→Bool) => binaryMarksReal (countedBinaryUnpackMarks b bits).1)
      (Measure.pi (fun _ : Fin (markSlots n m) => fairBitVectorLaw b)) (roundedMarksLaw n m b) := by
  exact (unpackRoundedMarks_measurePreserving n m b).comp (binaryMarkDecode_measurePreserving b)

end ProphetSecretary.Statistics.SharedPilot

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Analysis
variable {n m : ℕ}

def sampleMarkBitsM {M : Type→Type} [Monad M] (n m b : ℕ) (bit : M Bool) :
    M (MarkArray n m (Fin b→Bool)×ℕ) := do
  let q ← Vector.ofFnM (fun _ : Fin (markSlots n m) => Vector.ofFnM (fun _ : Fin b => bit))
  pure (fun i j => (q.get i).get j,8*(markSlots n m+1)*(b+1))

private lemma markCounter_bind {A B : Type} (x : StateM ℕ A) (f : A→StateM ℕ B) (c : ℕ) :
    ((x >>= f).run c).2=((f (x.run c).1).run (x.run c).2).2 := rfl
private lemma markCounter_pure {A : Type} (x : A) (c : ℕ) :
    ((pure x : StateM ℕ A).run c).2=c := rfl

/-- The number of reserved fair draws holds on every execution outcome. -/
lemma sampleMarkBitsM_counter (n m b : ℕ) (bit : StateM ℕ Bool)
    (h : ∀ c,(bit.run c).2=c+1) (c : ℕ) :
    ((sampleMarkBitsM n m b bit).run c).2=c+markSlots n m*b := by
  have hb (x : ℕ) : ((Vector.ofFnM (fun _ : Fin b => bit)).run x).2=x+b := by
    simpa only [Nat.mul_one] using uniformVectorM_counter bit 1 h b x
  simp only [sampleMarkBitsM,markCounter_bind,markCounter_pure,uniformVectorM_counter _ b hb]

lemma sampleMarkBitsM_work (n m b : ℕ) (bit : StateM ℕ Bool) (c : ℕ) :
    ((sampleMarkBitsM n m b bit).run c).1.2=8*(markSlots n m+1)*(b+1) := rfl

def fairMarkReadBudget (n m : ℕ) : ℕ :=markSlots n m*fairMarkBits n m

def fairMarkSetupBound (n m : ℕ) : ℕ :=fairMarkPrecisionWork (n.bits.length+m.bits.length+2)

def sharedPilotMarkWork (n m : ℕ) : ℕ :=
  fairMarkSetupBound n m+binaryMarkDecodeWork n m (fairMarkBits n m)+
    8*(markSlots n m+1)*(fairMarkBits n m+1)

lemma countedFairMarkBits_hardWork (n m : ℕ) :
    (countedFairMarkBits n m).2≤fairMarkSetupBound n m :=
  countedFairMarkBits_work n m _ (by omega) (by omega) (by omega)

lemma publicMarkBits_counter (n m : ℕ) (bit : StateM ℕ Bool)
    (h : ∀ c,(bit.run c).2=c+1) (c : ℕ) :
    ((sampleMarkBitsM n m (countedFairMarkBits n m).1 bit).run c).2=c+fairMarkReadBudget n m := by
  rw [sampleMarkBitsM_counter n m _ bit h c,countedFairMarkBits_value]
  rfl

lemma publicBinaryMarks_hardWork (n m : ℕ) (bits : MarkArray n m (Fin (fairMarkBits n m)→Bool)) :
    (countedFairMarkBits n m).2+(countedBinaryUnpackMarks (fairMarkBits n m) bits).2+
      8*(markSlots n m+1)*(fairMarkBits n m+1)≤sharedPilotMarkWork n m := by
  exact Nat.add_le_add_right (Nat.add_le_add (countedFairMarkBits_hardWork n m)
    (countedBinaryUnpackMarks_work _ bits)) _

variable {α : Type*} {N : α→ℕ}

/-- Precision, allocation, binary decoding and the fair-draw budget have
uniform polynomial bounds in the public dimensions. -/
theorem sharedPilotBinaryMarks_polynomial (hN : ∀ x,0<N x) {n m : α→ℕ}
    (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m) :
    HasPolynomialWorkBound N (fun x => fairMarkBits (n x) (m x)) ∧
    HasPolynomialWorkBound N (fun x => fairMarkReadBudget (n x) (m x)) ∧
    HasPolynomialWorkBound N (fun x => sharedPilotMarkWork (n x) (m x)) := by
  let c := HasPolynomialWorkBound.const N
  let add {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    HasPolynomialWorkBound.add hN hF hG
  let mul := @HasPolynomialWorkBound.mul α N
  let pow := @HasPolynomialWorkBound.pow α N
  have hSlots : HasPolynomialWorkBound N (fun x => markSlots (n x) (m x)) :=
    (mul hn (add (mul (c 3) hm) (c 1))).of_le (fun x => by rw [markSlots_eq])
  have hBits : HasPolynomialWorkBound N (fun x => fairMarkBits (n x) (m x)) :=
    (mul (pow hm 2) (pow (mul hn (add (mul (c 3) hm) (c 1))) 2)).of_le
      (fun x => fairMarkBits_le_demand (n x) (m x))
  have hnBits : HasPolynomialWorkBound N (fun x => (n x).bits.length) := hn.of_le (fun x => by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n x)))
  have hmBits : HasPolynomialWorkBound N (fun x => (m x).bits.length) := hm.of_le (fun x => by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=m x)))
  have hB := add (add hnBits hmBits) (c 2)
  have hSize := mul (c 64) (add hB (c 1))
  have hUnit := mul (c 200) (pow (add hSize (c 3)) 2)
  have hSetup : HasPolynomialWorkBound N (fun x => fairMarkSetupBound (n x) (m x)) :=
    add (add (mul (c 64) hUnit) (mul (c 3) hSize)) (c 3)
  have hDecode : HasPolynomialWorkBound N (fun x => binaryMarkDecodeWork (n x) (m x) (fairMarkBits (n x) (m x))) :=
    add (add (mul hSlots (add (mul (c 110) (pow (add hBits (c 2)) 3)) (c 3))) (c 2))
      (mul (c 4) (add hSlots (c 1)))
  have hAlloc := mul (mul (c 8) (add hSlots (c 1))) (add hBits (c 1))
  exact ⟨hBits,mul hSlots hBits,add (add hSetup hDecode) hAlloc⟩

end ProphetSecretary.Statistics.SharedPilot
