import ProphetSecretary.Statistics.Implementation.SharedPilotBinaryStatistics

/-! # The exact binary shared-pilot preparation

The displayed table is computed once from the stored shared-pilot statistics.
Every arithmetic primitive is the checked binary operation, including total
division on the zero-scale branch. The work and height bounds hold on all inputs.
-/
open scoped BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Analysis
variable {n m : ℕ}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

def binaryHorizonScale (s : BinaryRational) : BinaryRational × ℕ :=
  BinaryRational.countedOperation .mul (BinaryRational.ofRat 128) s

lemma binaryHorizonScale_value (s : BinaryRational) :
    (binaryHorizonScale s).1.value=128*s.value := by
  simp only [binaryHorizonScale,binaryOpValue,BinaryRational.ofRat_value]

lemma binaryHorizonScale_height (s : BinaryRational) (B : ℕ) (hs : RationalHeight s.value B) :
    RationalHeight (binaryHorizonScale s).1.value (8+B) := by
  rw [binaryHorizonScale_value]
  exact (rationalHeight_natCast 128 8 (by decide)).mul hs

lemma binaryHorizonScale_work (s : BinaryRational) (B : ℕ) (hs : RationalHeight s.value B) :
    (binaryHorizonScale s).2≤3600*(B+10)^3 := by
  have h128 : RationalHeight (BinaryRational.ofRat 128).value (8+B) := by
    rw [BinaryRational.ofRat_value]
    exact (rationalHeight_natCast 128 8 (by decide)).mono (by omega)
  have h := BinaryRational.countedOperation_work .mul (BinaryRational.ofRat 128) s (8+B) h128 (hs.mono (by omega))
  have he : 8+B+2=B+10 := by omega
  simpa only [binaryHorizonScale,he] using h

def binaryPrepare (hm : 1≤m) (pilot : Fin m → Fin n → BinaryTaggedValue)
    (inner : Fin (2*m) → Fin n → BinaryTaggedValue) : CountedPreparation BinaryRational n m :=
  let s := binaryStatistics hm pilot
  let H := binaryHorizonScale s.scale
  let rows := Vector.ofFn fun i => Vector.ofFn fun r => binaryUnitDisplay H.1 s.cutoff (inner r i)
  ⟨s.cutoff,s.scale,fun i r => ((rows.get i).get r).1,
    s.work+H.2+(∑ i : Fin n,∑ r : Fin (2*m),(((rows.get i).get r).2+3))+4⟩

def binaryPreparationWorkBound (n m B : ℕ) : ℕ :=
  binaryStatisticsWorkBound n m B+3600*(B+10)^3+n*(2*m)*(22000*(2*B+10)^3+3)+4

lemma binaryPrepare_work (hm : 1≤m) (pilot : Fin m → Fin n → BinaryTaggedValue)
    (inner : Fin (2*m) → Fin n → BinaryTaggedValue) (B : ℕ)
    (hp : ∀ r i,BinaryTaggedHeight B (pilot r i)) (hx : ∀ r i,BinaryTaggedHeight B (inner r i)) :
    (binaryPrepare hm pilot inner).work≤binaryPreparationWorkBound n m B := by
  have hs := binaryStatistics_work hm pilot B hp
  have hsH := binaryStatistics_height hm pilot B hp
  have hH := binaryHorizonScale_work (binaryStatistics hm pilot).scale B hsH.2
  have hHH := binaryHorizonScale_height (binaryStatistics hm pilot).scale B hsH.2
  have hCell (r : Fin (2*m)) (i : Fin n) :
      (binaryUnitDisplay (binaryHorizonScale (binaryStatistics hm pilot).scale).1
        (binaryStatistics hm pilot).cutoff (inner r i)).2≤22000*(2*B+10)^3 := by
    have h := binaryUnitDisplay_work _ _ _ B (8+B) hHH hsH.1 (hx r i)
    have he : B+(8+B)+2=2*B+10 := by omega
    simpa only [he] using h
  have hSum : (∑ i : Fin n,∑ r : Fin (2*m),
      ((binaryUnitDisplay (binaryHorizonScale (binaryStatistics hm pilot).scale).1
        (binaryStatistics hm pilot).cutoff (inner r i)).2+3))≤n*(2*m)*(22000*(2*B+10)^3+3) := by
    calc
      _≤∑ _i : Fin n,∑ _r : Fin (2*m),(22000*(2*B+10)^3+3) := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => Nat.add_le_add_right (hCell r i) 3
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring
  unfold binaryPrepare binaryPreparationWorkBound
  simp only [vector_get_ofFn]
  omega

lemma binaryPrepare_cutoff_value (hm : 1≤m) (pilot : Fin m → Fin n → BinaryTaggedValue)
    (inner : Fin (2*m) → Fin n → BinaryTaggedValue) :
    binaryTaggedValue (binaryPrepare hm pilot inner).cutoff=
      (countedPrepare hm (fun r i => binaryTaggedValue (pilot r i)) (fun r i => binaryTaggedValue (inner r i))).cutoff :=
  binaryStatistics_cutoff_value hm pilot

lemma binaryPrepare_scale_value (hm : 1≤m) (pilot : Fin m → Fin n → BinaryTaggedValue)
    (inner : Fin (2*m) → Fin n → BinaryTaggedValue) :
    (binaryPrepare hm pilot inner).scale.value=
      (countedPrepare hm (fun r i => binaryTaggedValue (pilot r i)) (fun r i => binaryTaggedValue (inner r i))).scale :=
  binaryStatistics_scale_value hm pilot

lemma binaryPrepare_displayed_value (hm : 1≤m) (pilot : Fin m → Fin n → BinaryTaggedValue)
    (inner : Fin (2*m) → Fin n → BinaryTaggedValue) (i : Fin n) (r : Fin (2*m)) :
    ((binaryPrepare hm pilot inner).displayed i r).value=
      (countedPrepare hm (fun r i => binaryTaggedValue (pilot r i)) (fun r i => binaryTaggedValue (inner r i))).displayed i r := by
  simp only [binaryPrepare,countedPrepare,vector_get_ofFn,binaryUnitDisplay_value,binaryHorizonScale_value,
    binaryStatistics_cutoff_value,binaryStatistics_scale_value]

lemma binaryPrepare_height (hm : 1≤m) (pilot : Fin m → Fin n → BinaryTaggedValue)
    (inner : Fin (2*m) → Fin n → BinaryTaggedValue) (B : ℕ)
    (hp : ∀ r i,BinaryTaggedHeight B (pilot r i)) (hx : ∀ r i,BinaryTaggedHeight B (inner r i)) :
    BinaryTaggedHeight B (binaryPrepare hm pilot inner).cutoff ∧
      RationalHeight (binaryPrepare hm pilot inner).scale.value B ∧
      ∀ i r,RationalHeight ((binaryPrepare hm pilot inner).displayed i r).value (8+2*B) := by
  have hs := binaryStatistics_height hm pilot B hp
  refine ⟨hs.1,hs.2,?_⟩
  intro i r
  rw [binaryPrepare_displayed_value]
  exact (countedPrepare_height hm _ _ B hp (fun r i => (hx r i).1)).2.2 i r

/-- The executable preparation reads the pilot and inner tables from one
reservoir of exactly `3m` observations per identity. -/
def binaryRawPrepare (hm : 1≤m) (y : Fin n → Fin (sampleBudget m) → BinaryRational)
    (pilotTags : Fin m → Fin n → BinaryRational) (innerTags : Fin (2*m) → Fin n → BinaryRational) :
    CountedPreparation BinaryRational n m :=
  let a := rawBlocks y
  binaryPrepare hm (fun r i => (a.1 i r,pilotTags r i)) (fun r i => (a.2 i r,innerTags r i))

lemma binaryRawPrepare_work (hm : 1≤m) (y : Fin n → Fin (sampleBudget m) → BinaryRational)
    (pilotTags : Fin m → Fin n → BinaryRational) (innerTags : Fin (2*m) → Fin n → BinaryRational) (B : ℕ)
    (hy : ∀ i r,RationalHeight (y i r).value B)
    (hp : ∀ r i,RationalHeight (pilotTags r i).value B)
    (hi : ∀ r i,RationalHeight (innerTags r i).value B) :
    (binaryRawPrepare hm y pilotTags innerTags).work≤binaryPreparationWorkBound n m B := by
  exact binaryPrepare_work hm _ _ B (fun r i => ⟨hy i _,hp r i⟩) (fun r i => ⟨hy i _,hi r i⟩)

lemma binaryRawPrepare_height (hm : 1≤m) (y : Fin n → Fin (sampleBudget m) → BinaryRational)
    (pilotTags : Fin m → Fin n → BinaryRational) (innerTags : Fin (2*m) → Fin n → BinaryRational) (B : ℕ)
    (hy : ∀ i r,RationalHeight (y i r).value B)
    (hp : ∀ r i,RationalHeight (pilotTags r i).value B)
    (hi : ∀ r i,RationalHeight (innerTags r i).value B) :
    BinaryTaggedHeight B (binaryRawPrepare hm y pilotTags innerTags).cutoff ∧
      RationalHeight (binaryRawPrepare hm y pilotTags innerTags).scale.value B ∧
      ∀ i r,RationalHeight ((binaryRawPrepare hm y pilotTags innerTags).displayed i r).value (8+2*B) := by
  exact binaryPrepare_height hm _ _ B (fun r i => ⟨hy i _,hp r i⟩) (fun r i => ⟨hy i _,hi r i⟩)

lemma binaryRawPrepare_value (hm : 1≤m) (y : Fin n → Fin (sampleBudget m) → BinaryRational)
    (pilotTags : Fin m → Fin n → BinaryRational) (innerTags : Fin (2*m) → Fin n → BinaryRational) :
    let q := binaryRawPrepare hm y pilotTags innerTags
    let r := countedRawPrepare hm (fun i j => (y i j).value) (fun j i => (pilotTags j i).value)
      (fun j i => (innerTags j i).value)
    binaryTaggedValue q.cutoff=r.cutoff ∧ q.scale.value=r.scale ∧
      ∀ i j,(q.displayed i j).value=r.displayed i j := by
  let a := fun r i => ((rawBlocks y).1 i r,pilotTags r i)
  let b := fun r i => ((rawBlocks y).2 i r,innerTags r i)
  exact ⟨binaryPrepare_cutoff_value hm a b,binaryPrepare_scale_value hm a b,binaryPrepare_displayed_value hm a b⟩

end ProphetSecretary.Statistics.SharedPilot
