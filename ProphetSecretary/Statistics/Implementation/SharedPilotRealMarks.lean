import ProphetSecretary.Statistics.Implementation.RealFairKeyCall
import ProphetSecretary.Statistics.Implementation.SharedPilotBinaryMarks

/-! # Measured real-arithmetic shared-pilot marks

The measured public precision and flat fair-word array are shared with the
binary backend. Decoding uses real arithmetic and has the same exact finite
product law before any observation is read.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Analysis ProphetSecretary.Model ProphetSecretary.Probability ProphetSecretary.Statistics.Calibration
variable {n m : ℕ}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

noncomputable def countedRealUnpackMarks (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) : Marks n m ℝ × ℕ :=
  let words := Vector.ofFn fun j => countedRealDyadic b (bits j)
  (unpackMarks (fun j => (words.get j).1),(∑ j : Fin (markSlots n m),(words.get j).2)+8*markSlots n m+8)

def realMarkDecodeWork (n m b : ℕ) : ℕ :=markSlots n m*(10*b+14)+8

lemma countedRealUnpackMarks_work (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) :
    (countedRealUnpackMarks b bits).2≤realMarkDecodeWork n m b := by
  simp only [countedRealUnpackMarks,vector_get_ofFn,countedRealDyadic_work,realMarkDecodeWork,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  nlinarith

lemma countedRealUnpackMarks_value (b : ℕ) (bits : MarkArray n m (Fin b→Bool)) :
    (countedRealUnpackMarks b bits).1=unpackMarks (fairMarkDecoder b bits) := by
  have h : (fun j => (countedRealDyadic b (bits j)).1)=fairMarkDecoder b bits := by
    funext j
    rw [countedRealDyadic_value]
    simp only [countedDyadicUniform,countedFairBitsIndex_value,fairMarkDecoder]
    exact gridPoint_ratCast _ _
  simp only [countedRealUnpackMarks,vector_get_ofFn,h]

lemma realUnpackMarks_measurePreserving (b : ℕ) :
    MeasurePreserving (fun bits : MarkArray n m (Fin b→Bool) => (countedRealUnpackMarks b bits).1)
      (Measure.pi (fun _ : Fin (markSlots n m) => fairBitVectorLaw b)) (roundedMarksLaw n m b) := by
  have h : (fun bits : MarkArray n m (Fin b→Bool) => (countedRealUnpackMarks b bits).1)=
      fun bits => binaryMarksReal (countedBinaryUnpackMarks b bits).1 := by
    funext bits
    rw [countedRealUnpackMarks_value,countedBinaryUnpackMarks_value]
  rw [h]
  exact binaryUnpackMarks_measurePreserving b

def realSharedPilotMarkWork (n m : ℕ) : ℕ :=
  fairMarkSetupBound n m+realMarkDecodeWork n m (fairMarkBits n m)+
    8*(markSlots n m+1)*(fairMarkBits n m+1)

lemma publicRealMarks_hardWork (n m : ℕ) (bits : MarkArray n m (Fin (fairMarkBits n m)→Bool)) :
    (countedFairMarkBits n m).2+(countedRealUnpackMarks (fairMarkBits n m) bits).2+
      8*(markSlots n m+1)*(fairMarkBits n m+1)≤realSharedPilotMarkWork n m :=
  Nat.add_le_add_right (Nat.add_le_add (countedFairMarkBits_hardWork n m) (countedRealUnpackMarks_work _ bits)) _

lemma sharedPilotRealMarks_polynomial {α : Type*} {N : α→ℕ} (hN : ∀ x,0<N x) {n m : α→ℕ}
    (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m) :
    HasPolynomialWorkBound N (fun x => fairMarkBits (n x) (m x)) ∧
    HasPolynomialWorkBound N (fun x => fairMarkReadBudget (n x) (m x)) ∧
    HasPolynomialWorkBound N (fun x => realSharedPilotMarkWork (n x) (m x)) := by
  obtain ⟨hBits,hReads,hBinary⟩ := sharedPilotBinaryMarks_polynomial hN hn hm
  let c := HasPolynomialWorkBound.const N
  let add {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    HasPolynomialWorkBound.add hN hF hG
  let mul := @HasPolynomialWorkBound.mul α N
  have hSlots : HasPolynomialWorkBound N (fun x => markSlots (n x) (m x)) :=
    (mul hn (add (mul (c 3) hm) (c 1))).of_le (fun x => by rw [markSlots_eq])
  have hDecode : HasPolynomialWorkBound N (fun x => realMarkDecodeWork (n x) (m x) (fairMarkBits (n x) (m x))) :=
    add (mul hSlots (add (mul (c 10) hBits) (c 14))) (c 8)
  have hSetup : HasPolynomialWorkBound N (fun x => fairMarkSetupBound (n x) (m x)) :=
    hBinary.of_le (fun x => by unfold sharedPilotMarkWork; omega)
  have hAlloc := mul (mul (c 8) (add hSlots (c 1))) (add hBits (c 1))
  exact ⟨hBits,hReads,add (add hSetup hDecode) hAlloc⟩

end ProphetSecretary.Statistics.SharedPilot
