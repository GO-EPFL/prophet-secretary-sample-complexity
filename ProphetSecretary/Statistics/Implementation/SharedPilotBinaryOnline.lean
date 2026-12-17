import ProphetSecretary.Statistics.Implementation.SharedPilotBinaryPreparation
import ProphetSecretary.Statistics.CountedOnlineCalibration

/-! # Binary online execution of the shared-pilot transformation

The stored transformation maps only observed values. Presence flags and
arrival labels remain unchanged, so the bounded callback uses the same
prefix rank. All work bounds hold on every encoded input.
-/
open scoped BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Analysis ProphetSecretary.Statistics.Calibration
variable {n m : ℕ} {T : Type*}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

def binaryHistoryValue (hist : ValueHistory n T BinaryRational) : ValueHistory n T ℚ :=
  fun i => (hist i).map (fun a => (a.1,a.2.value))

def binaryHistoryDisplay (H : BinaryRational) (cutoff : BinaryTaggedValue) (tags : Fin n → BinaryRational)
    (hist : ValueHistory n T BinaryRational) : ValueHistory n T BinaryRational × ℕ :=
  let rows := Vector.ofFn fun i => match hist i with
    | none => (none,2)
    | some (t,x) => let d := binaryUnitDisplay H cutoff (x,tags i); (some (t,d.1),d.2+3)
  (fun i => (rows.get i).1,(∑ i : Fin n,(rows.get i).2)+3)

lemma binaryHistoryDisplay_value (H : BinaryRational) (cutoff : BinaryTaggedValue) (tags : Fin n → BinaryRational)
    (hist : ValueHistory n T BinaryRational) :
    binaryHistoryValue (binaryHistoryDisplay H cutoff tags hist).1=
      (countedHistoryDisplay H.value (binaryTaggedValue cutoff) (fun i => (tags i).value) (binaryHistoryValue hist)).1 := by
  funext i
  simp only [binaryHistoryDisplay,binaryHistoryValue,countedHistoryDisplay_value,vector_get_ofFn]
  cases hist i <;> simp only [Option.map_none,Option.map_some,binaryUnitDisplay_value,binaryTaggedValue]

lemma binaryHistoryDisplay_isSome (H : BinaryRational) (cutoff : BinaryTaggedValue) (tags : Fin n → BinaryRational)
    (hist : ValueHistory n T BinaryRational) (i : Fin n) :
    ((binaryHistoryDisplay H cutoff tags hist).1 i).isSome=(hist i).isSome := by
  simp only [binaryHistoryDisplay,vector_get_ofFn]
  cases hist i <;> rfl

lemma binaryHistoryDisplay_rank (H : BinaryRational) (cutoff : BinaryTaggedValue) (tags : Fin n → BinaryRational)
    (hist : ValueHistory n T BinaryRational) (i : Fin n) :
    onlineQueryRank (binaryHistoryDisplay H cutoff tags hist).1 i=onlineQueryRank hist i := by
  unfold onlineQueryRank
  congr 1
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,binaryHistoryDisplay_isSome]

lemma binaryHistoryDisplay_height (H : BinaryRational) (cutoff : BinaryTaggedValue) (tags : Fin n → BinaryRational)
    (hist : ValueHistory n T BinaryRational) {B S : ℕ} (hH : RationalHeight H.value S)
    (hTags : ∀ i,RationalHeight (tags i).value B)
    (hHist : ∀ i t x,hist i=some (t,x) → RationalHeight x.value B) :
    ∀ i t x,(binaryHistoryDisplay H cutoff tags hist).1 i=some (t,x) → RationalHeight x.value (B+S) := by
  intro i t x hx
  simp only [binaryHistoryDisplay,vector_get_ofFn] at hx
  cases he : hist i with
  | none => simp only [he] at hx; contradiction
  | some a =>
    obtain ⟨s,y⟩ := a
    simp only [he,Option.some.injEq,Prod.mk.injEq] at hx
    rw [←hx.2]
    exact binaryUnitDisplay_height H cutoff (y,tags i) hH ⟨hHist i s y he,hTags i⟩

lemma binaryHistoryDisplay_work (H : BinaryRational) (cutoff : BinaryTaggedValue) (tags : Fin n → BinaryRational)
    (hist : ValueHistory n T BinaryRational) (B S : ℕ) (hH : RationalHeight H.value S)
    (hCut : BinaryTaggedHeight B cutoff) (hTags : ∀ i,RationalHeight (tags i).value B)
    (hHist : ∀ i t x,hist i=some (t,x) → RationalHeight x.value B) :
    (binaryHistoryDisplay H cutoff tags hist).2≤n*(22000*(B+S+2)^3+3)+3 := by
  unfold binaryHistoryDisplay
  simp only [vector_get_ofFn]
  apply Nat.add_le_add_right
  calc
    _≤∑ _i : Fin n,(22000*(B+S+2)^3+3) := by
      apply Finset.sum_le_sum
      intro i _
      cases he : hist i with
      | none => dsimp only; omega
      | some a =>
        obtain ⟨t,x⟩ := a
        exact Nat.add_le_add_right (binaryUnitDisplay_work H cutoff (x,tags i) B S hH hCut ⟨hHist i t x he,hTags i⟩) 3
    _=_ := by simp

def binaryZeroTest (x : BinaryRational) : Bool × ℕ :=
  let a := countedBinaryLE x 0
  let b := countedBinaryLE 0 x
  (a.1 && b.1,a.2+b.2+3)

lemma binaryZeroTest_value (x : BinaryRational) : (binaryZeroTest x).1=true ↔ x.value=0 := by
  simp only [binaryZeroTest,Bool.and_eq_true,countedBinaryLE_value,BinaryRational.zero_value]
  exact le_antisymm_iff.symm

lemma binaryZeroTest_work (x : BinaryRational) (B : ℕ) (hx : RationalHeight x.value B) :
    (binaryZeroTest x).2≤6810*(B+2)^3 := by
  have h1 := countedBinaryLE_work x 0 B hx (binaryZeroHeight B)
  have h2 := countedBinaryLE_work 0 x B (binaryZeroHeight B) hx
  have hp := Nat.one_le_pow 3 (B+2) (by omega)
  dsimp only [binaryZeroTest]
  omega

def binaryPositiveRetention (t z : BinaryTaggedValue) : Bool × ℕ :=
  let r := binaryRetain t z
  let c := countedBinaryLE r.1 0
  (!c.1,r.2+c.2+3)

lemma binaryPositiveRetention_value (t z : BinaryTaggedValue) :
    (binaryPositiveRetention t z).1=true ↔ 0<countedRetain (binaryTaggedValue t) (binaryTaggedValue z) := by
  have h := not_congr (countedBinaryLE_value (binaryRetain t z).1 0)
  simpa only [binaryPositiveRetention,Bool.not_eq_true',Bool.eq_false_iff,
    BinaryRational.zero_value,binaryRetain_value,not_le] using h

lemma binaryPositiveRetention_work (t z : BinaryTaggedValue) (B : ℕ)
    (ht : BinaryTaggedHeight B t) (hz : BinaryTaggedHeight B z) :
    (binaryPositiveRetention t z).2≤13630*(B+2)^3 := by
  have hr := binaryRetain_work B t z ht hz
  have hc := countedBinaryLE_work (binaryRetain t z).1 0 B (binaryRetain_height B t z hz) (binaryZeroHeight B)
  have hp := Nat.one_le_pow 3 (B+2) (by omega)
  dsimp only [binaryPositiveRetention]
  omega

def binaryPreparationValue (q : CountedPreparation BinaryRational n m) : CountedPreparation ℚ n m :=
  ⟨binaryTaggedValue q.cutoff,q.scale.value,fun i r => (q.displayed i r).value,q.work⟩

def binaryOnline (q : CountedPreparation BinaryRational n m) (tags : Fin n → BinaryRational)
    (inner : T → Fin n → BinaryRational → ValueHistory n T BinaryRational → Bool × ℕ)
    (t : T) (i : Fin n) (x : BinaryRational) (hist : ValueHistory n T BinaryRational) : Bool × ℕ :=
  let zero := binaryZeroTest q.scale
  if zero.1 then
    let a := binaryPositiveRetention q.cutoff (x,tags i)
    (a.1,zero.2+a.2+3)
  else
    let H := binaryHorizonScale q.scale
    let a := binaryUnitDisplay H.1 q.cutoff (x,tags i)
    let h := binaryHistoryDisplay H.1 q.cutoff tags hist
    let f := inner t i a.1 h.1
    (f.1,zero.2+H.2+a.2+h.2+f.2+6)

/-- The online semantic bridge retains the actual prefix rank, so it
applies directly to the cached bounded rank learner. -/
theorem binaryOnline_value (q : CountedPreparation BinaryRational n m) (tags : Fin n → BinaryRational)
    (inner : T → Fin n → BinaryRational → ValueHistory n T BinaryRational → Bool × ℕ)
    (ref : T → Fin n → ℚ → ValueHistory n T ℚ → Bool × ℕ)
    (t : T) (i : Fin n) (x : BinaryRational) (hist : ValueHistory n T BinaryRational)
    (hInner : ∀ y h,onlineQueryRank h i=onlineQueryRank hist i →
      (inner t i y h).1=(ref t i y.value (binaryHistoryValue h)).1) :
    (binaryOnline q tags inner t i x hist).1=
      (countedOnline (binaryPreparationValue q) (fun i => (tags i).value) ref t i x.value (binaryHistoryValue hist)).1 := by
  have hZ := binaryZeroTest_value q.scale
  unfold binaryOnline countedOnline binaryPreparationValue
  dsimp only
  by_cases hs : q.scale.value=0
  · simp only [if_pos hs,if_pos (hZ.mpr hs)]
    apply Bool.eq_iff_iff.mpr
    rw [binaryPositiveRetention_value,decide_eq_true_eq]
    rfl
  · simp only [if_neg hs,if_neg (mt hZ.mp hs)]
    let H := (binaryHorizonScale q.scale).1
    let a := (binaryUnitDisplay H q.cutoff (x,tags i)).1
    let h := (binaryHistoryDisplay H q.cutoff tags hist).1
    have hF := hInner a h (binaryHistoryDisplay_rank H q.cutoff tags hist i)
    rw [binaryHistoryDisplay_value,binaryHorizonScale_value] at hF
    have hA : a.value=(countedUnitDisplay (128*q.scale.value) (binaryTaggedValue q.cutoff) (x.value,(tags i).value)).1 := by
      dsimp only [a,H]
      rw [binaryUnitDisplay_value,binaryHorizonScale_value]
      rfl
    rw [hA] at hF
    exact hF

def binaryOnlineOverhead (n B : ℕ) : ℕ :=
  6810*(B+2)^3+13630*(B+2)^3+3600*(B+10)^3+(n+1)*(22000*(2*B+10)^3+3)+10

theorem binaryOnline_work (q : CountedPreparation BinaryRational n m) (tags : Fin n → BinaryRational)
    (inner : T → Fin n → BinaryRational → ValueHistory n T BinaryRational → Bool × ℕ)
    (t : T) (i : Fin n) (x : BinaryRational) (hist : ValueHistory n T BinaryRational)
    (B W : ℕ) (hScale : RationalHeight q.scale.value B) (hCut : BinaryTaggedHeight B q.cutoff)
    (hTags : ∀ j,RationalHeight (tags j).value B) (hx : RationalHeight x.value B)
    (hHist : ∀ j s y,hist j=some (s,y) → RationalHeight y.value B)
    (hInner : ∀ y h,onlineQueryRank h i=onlineQueryRank hist i → RationalHeight y.value (8+2*B) →
      (∀ j s z,h j=some (s,z) → RationalHeight z.value (8+2*B)) → (inner t i y h).2≤W) :
    (binaryOnline q tags inner t i x hist).2≤W+binaryOnlineOverhead n B := by
  have hZ := binaryZeroTest_work q.scale B hScale
  have hR := binaryPositiveRetention_work q.cutoff (x,tags i) B hCut ⟨hx,hTags i⟩
  have hS := binaryHorizonScale_work q.scale B hScale
  let H := (binaryHorizonScale q.scale).1
  let a := binaryUnitDisplay H q.cutoff (x,tags i)
  let h := binaryHistoryDisplay H q.cutoff tags hist
  have hH : RationalHeight H.value (8+B) := binaryHorizonScale_height q.scale B hScale
  have hA : a.2≤22000*(2*B+10)^3 := by
    have he : B+(8+B)+2=2*B+10 := by omega
    simpa only [he] using binaryUnitDisplay_work H q.cutoff (x,tags i) B (8+B) hH hCut ⟨hx,hTags i⟩
  have hW : h.2≤n*(22000*(2*B+10)^3+3)+3 := by
    have he : B+(8+B)+2=2*B+10 := by omega
    simpa only [he] using binaryHistoryDisplay_work H q.cutoff tags hist B (8+B) hH hCut hTags hHist
  have hAH : RationalHeight a.1.value (8+2*B) := by
    have he : B+(8+B)=8+2*B := by omega
    simpa only [he] using binaryUnitDisplay_height H q.cutoff (x,tags i) hH ⟨hx,hTags i⟩
  have hHH : ∀ j s z,h.1 j=some (s,z) → RationalHeight z.value (8+2*B) := by
    have he : B+(8+B)=8+2*B := by omega
    simpa only [he] using binaryHistoryDisplay_height H q.cutoff tags hist hH hTags hHist
  have hI := hInner a.1 h.1 (binaryHistoryDisplay_rank H q.cutoff tags hist i) hAH hHH
  unfold binaryOnline binaryOnlineOverhead
  dsimp only
  split_ifs
  · omega
  · change (binaryZeroTest q.scale).2+(binaryHorizonScale q.scale).2+a.2+h.2+(inner t i a.1 h.1).2+6≤_
    rw [Nat.add_mul (n:ℕ) 1,Nat.one_mul]
    omega

end ProphetSecretary.Statistics.SharedPilot
