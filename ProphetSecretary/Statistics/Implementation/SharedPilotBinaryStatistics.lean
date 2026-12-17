import ProphetSecretary.Statistics.Implementation.SharedPilotBinaryArithmetic
import ProphetSecretary.Probability.BinaryMedian

/-! # Binary statistics of the shared pilot

Tagged row maxima are stored once. Their minimum determines the cutoff;
the numeric projection of their quantile determines the scale.
-/
open scoped BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Statistics.Calibration
variable {n m : ℕ}

private lemma binaryVector_get_ofFn {α : Type*} {k : ℕ} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private def countedSelectionScan {α : Type*} (pick : α → α → α × ℕ) :
    α → List α → α × ℕ
  | a, [] => (a,1)
  | a, b::l =>
    let p := pick a b
    let q := countedSelectionScan pick p.1 l
    (q.1,p.2+q.2+2)

private lemma countedSelectionScan_value {α β : Type*} [LinearOrder β]
    (view : α → β) (pick : α → α → α × ℕ)
    (hp : ∀ a b, view (pick a b).1 = max (view a) (view b)) (a : α) (l : List α) :
    view (countedSelectionScan pick a l).1 =
      (countedMaximumFrom (view a) (l.map view)).1 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [countedSelectionScan,countedMaximumFrom,List.map_cons,ih,hp]

private lemma countedSelectionScan_bounds {α : Type*}
    (pick : α → α → α × ℕ) (P : α → Prop) (U : ℕ) (hU : 1≤U)
    (hp : ∀ a b, P a → P b → P (pick a b).1 ∧ (pick a b).2+2≤U)
    (a : α) (l : List α) (ha : P a) (hl : ∀ b∈l, P b) :
    P (countedSelectionScan pick a l).1 ∧
      (countedSelectionScan pick a l).2≤(l.length+1)*U := by
  induction l generalizing a with
  | nil => simpa [countedSelectionScan] using And.intro ha hU
  | cons b l ih =>
    have h := hp a b ha (hl b List.mem_cons_self)
    have hs := ih _ h.1 (fun c hc => hl c (List.mem_cons_of_mem b hc))
    refine ⟨hs.1,?_⟩
    change (pick a b).2+(countedSelectionScan pick (pick a b).1 l).2+2≤(l.length+1+1)*U
    rw [Nat.add_mul (l.length+1) 1,Nat.one_mul]
    omega

private def countedTaggedMax (a b : BinaryTaggedValue) : BinaryTaggedValue × ℕ :=
  let c := countedBinaryTaggedLT a b
  (if c.1 then b else a,c.2+2)

private def countedTaggedMin (a b : BinaryTaggedValue) : BinaryTaggedValue × ℕ :=
  let c := countedBinaryTaggedLT b a
  (if c.1 then b else a,c.2+2)

private def binaryTaggedLex (a : BinaryTaggedValue) : Lex (ℚ × ℚ) :=
  toLex (binaryTaggedValue a)

private lemma countedTaggedMax_value (a b : BinaryTaggedValue) :
    binaryTaggedLex (countedTaggedMax a b).1 = max (binaryTaggedLex a) (binaryTaggedLex b) := by
  have he : (countedBinaryTaggedLT a b).1=true ↔ binaryTaggedLex a<binaryTaggedLex b :=
    countedBinaryTaggedLT_value a b
  by_cases h : (countedBinaryTaggedLT a b).1=true
  · simp [countedTaggedMax,h,max_eq_right (he.mp h).le]
  · simp [countedTaggedMax,h,max_eq_left (le_of_not_gt (mt he.mpr h))]

private lemma countedTaggedMin_value (a b : BinaryTaggedValue) :
    (show (Lex (ℚ × ℚ))ᵒᵈ from binaryTaggedLex (countedTaggedMin a b).1) =
      max (show (Lex (ℚ × ℚ))ᵒᵈ from binaryTaggedLex a) (binaryTaggedLex b) := by
  have he : (countedBinaryTaggedLT b a).1=true ↔ binaryTaggedLex b<binaryTaggedLex a :=
    countedBinaryTaggedLT_value b a
  change binaryTaggedLex (countedTaggedMin a b).1 = min (binaryTaggedLex a) (binaryTaggedLex b)
  by_cases h : (countedBinaryTaggedLT b a).1=true
  · simp [countedTaggedMin,h,min_eq_right (he.mp h).le]
  · simp [countedTaggedMin,h,min_eq_left (le_of_not_gt (mt he.mpr h))]

private def binaryTaggedUnit (B : ℕ) : ℕ := 10220*(B+2)^3

private lemma countedTaggedMax_bounds (B : ℕ) (a b : BinaryTaggedValue)
    (ha : BinaryTaggedHeight B a) (hb : BinaryTaggedHeight B b) :
    BinaryTaggedHeight B (countedTaggedMax a b).1 ∧ (countedTaggedMax a b).2+2≤binaryTaggedUnit B := by
  have hw := countedBinaryTaggedLT_work a b B ha hb
  have h := Nat.one_le_pow 3 (B+2) (by omega)
  unfold countedTaggedMax binaryTaggedUnit
  dsimp only
  exact ⟨by split <;> assumption,by omega⟩

private lemma countedTaggedMin_bounds (B : ℕ) (a b : BinaryTaggedValue)
    (ha : BinaryTaggedHeight B a) (hb : BinaryTaggedHeight B b) :
    BinaryTaggedHeight B (countedTaggedMin a b).1 ∧ (countedTaggedMin a b).2+2≤binaryTaggedUnit B := by
  have hw := countedBinaryTaggedLT_work b a B hb ha
  have h := Nat.one_le_pow 3 (B+2) (by omega)
  unfold countedTaggedMin binaryTaggedUnit
  dsimp only
  exact ⟨by split <;> assumption,by omega⟩

private def countedBinaryTaggedRow (hn : 0<n) (f : Fin n → BinaryTaggedValue) : BinaryTaggedValue × ℕ :=
  let q := countedSelectionScan countedTaggedMax (f ⟨0,hn⟩) (List.ofFn f)
  (q.1,q.2+n+1)


lemma binaryTaggedRow_value (hn : 0<n) (a : Fin n → BinaryTaggedValue) :
    binaryTaggedLex (countedBinaryTaggedRow hn a).1=
      (countedFiniteMaximum hn (fun i => binaryTaggedLex (a i))).1 := by
  change binaryTaggedLex (countedSelectionScan countedTaggedMax (a ⟨0,hn⟩) (List.ofFn a)).1=_
  rw [countedSelectionScan_value binaryTaggedLex countedTaggedMax countedTaggedMax_value]
  simp only [countedFiniteMaximum,List.map_ofFn,Function.comp_def]

lemma binaryTaggedRow_bounds (hn : 0<n) (a : Fin n → BinaryTaggedValue) (B : ℕ)
    (ha : ∀ i,BinaryTaggedHeight B (a i)) :
    BinaryTaggedHeight B (countedBinaryTaggedRow hn a).1 ∧
      (countedBinaryTaggedRow hn a).2≤(n+1)*binaryTaggedUnit B+n+1 := by
  have hU : 1≤binaryTaggedUnit B := by
    have h := Nat.one_le_pow 3 (B+2) (by omega)
    unfold binaryTaggedUnit
    omega
  have h := countedSelectionScan_bounds countedTaggedMax (BinaryTaggedHeight B) (binaryTaggedUnit B) hU
    (countedTaggedMax_bounds B) (a ⟨0,hn⟩) (List.ofFn a) (ha _) (by
      intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact ha i)
  exact ⟨h.1,by simpa only [countedBinaryTaggedRow,List.length_ofFn] using Nat.add_le_add_right (Nat.add_le_add_right h.2 n) 1⟩

def binaryQuantile (k : Fin m) (x : Fin m → BinaryRational) : BinaryRational × ℕ :=
  let q := countedBinaryInsertionSort (List.ofFn x)
  (q.1.get ⟨k.val,by rw [countedBinaryInsertionSort_value,List.length_insertionSort,List.length_ofFn]; exact k.isLt⟩,
    q.2+3*m+1)

lemma binaryQuantile_eq (k : Fin m) (x : Fin m → BinaryRational) :
    (binaryQuantile k x).1=(countedOrderStatistic k x).1 := by
  have he : (countedBinaryInsertionSort (List.ofFn x)).1=
      (countedInsertionSort (fun a b => b≤a) (List.ofFn x)).1 := by
    rw [countedBinaryInsertionSort_value,countedInsertionSort_value]
  have h := congrArg (fun l : List BinaryRational => l[k.val]?) he
  have hB : k.val<(countedBinaryInsertionSort (List.ofFn x)).1.length := by
    rw [countedBinaryInsertionSort_value,List.length_insertionSort,List.length_ofFn]
    exact k.isLt
  have hG : k.val<(countedInsertionSort (fun a b => b≤a) (List.ofFn x)).1.length := by
    rw [countedInsertionSort_value,List.length_insertionSort,List.length_ofFn]
    exact k.isLt
  rw [List.getElem?_eq_getElem hB,List.getElem?_eq_getElem hG] at h
  exact Option.some.inj h

lemma binaryQuantile_value (k : Fin m) (x : Fin m → BinaryRational) :
    (binaryQuantile k x).1.value=(countedOrderStatistic k (fun r => (x r).value)).1 := by
  rw [binaryQuantile_eq]
  exact (countedOrderStatistic_map BinaryRational.value BinaryRational.value_strictMono.monotone k x).symm

lemma binaryQuantile_height (k : Fin m) (x : Fin m → BinaryRational) (B : ℕ)
    (hx : ∀ i,RationalHeight (x i).value B) : RationalHeight (binaryQuantile k x).1.value B := by
  rw [binaryQuantile_value,countedOrderStatistic_value]
  obtain ⟨i,hi⟩ := sampleOrderStatistic_eq_coordinate (k.val+1) (by omega) (by simp only [Fintype.card_fin]; omega)
    (fun i => (x i).value)
  rw [hi]
  exact hx i

lemma binaryQuantile_work (k : Fin m) (x : Fin m → BinaryRational) (B : ℕ)
    (hx : ∀ i,RationalHeight (x i).value B) :
    (binaryQuantile k x).2≤2*(m+1)^2*(3400*(B+2)^3+5)+3*m+1 := by
  have h := countedBinaryInsertionSort_work (List.ofFn x) B (by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact hx i)
  simpa only [binaryQuantile,List.length_ofFn] using Nat.add_le_add_right (Nat.add_le_add_right h (3*m)) 1

def binaryStatistics (hm : 1≤m) (a : Fin m → Fin n → BinaryTaggedValue) : CountedStatistics BinaryRational :=
  if hn : 0<n then
    let rows := Vector.ofFn (fun r : Fin m => countedBinaryTaggedRow hn (a r))
    let v := fun r : Fin m => (rows.get r).1
    let c := countedSelectionScan countedTaggedMin (v ⟨0,by omega⟩) (List.ofFn v)
    let q := binaryQuantile ⟨scaleRank m-1,by have hp := scaleRank_pos hm; have hl := scaleRank_le hm; omega⟩
      (fun r => (v r).1)
    let s := BinaryRational.countedOperation .maximum 0 q.1
    ⟨c.1,s.1,c.2+q.2+s.2+(∑ r : Fin m,(rows.get r).2)+6*m+8⟩
  else ⟨(0,0),0,1⟩

def binaryStatisticsWorkBound (n m B : ℕ) : ℕ :=
  (m+1)*(10220*(B+2)^3)+2*(m+1)^2*(3400*(B+2)^3+5)+3*m+1+
    3600*(B+2)^3+m*((n+1)*(10220*(B+2)^3)+n+1)+6*m+8

lemma binaryStatistics_work (hm : 1≤m) (a : Fin m → Fin n → BinaryTaggedValue) (B : ℕ)
    (ha : ∀ r i,BinaryTaggedHeight B (a r i)) :
    (binaryStatistics hm a).work≤binaryStatisticsWorkBound n m B := by
  have hB : 1≤(B+2)^3 := Nat.one_le_pow _ _ (by omega)
  have hU : 1≤binaryTaggedUnit B := by unfold binaryTaggedUnit; omega
  unfold binaryStatistics
  split_ifs with hn
  · let rows := fun r : Fin m => countedBinaryTaggedRow hn (a r)
    have hr (r : Fin m) := binaryTaggedRow_bounds hn (a r) B (ha r)
    have hc := countedSelectionScan_bounds countedTaggedMin (BinaryTaggedHeight B) (binaryTaggedUnit B) hU
      (countedTaggedMin_bounds B) (rows ⟨0,by omega⟩).1 (List.ofFn (fun r => (rows r).1))
      (hr _).1 (by intro b hb; obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hb; exact (hr r).1)
    have hq := binaryQuantile_work
      (⟨scaleRank m-1,by have hp := scaleRank_pos hm; have hl := scaleRank_le hm; omega⟩ : Fin m)
      (fun r => (rows r).1.1) B (fun r => (hr r).1.1)
    have hqH := binaryQuantile_height
      (⟨scaleRank m-1,by have hp := scaleRank_pos hm; have hl := scaleRank_le hm; omega⟩ : Fin m)
      (fun r => (rows r).1.1) B (fun r => (hr r).1.1)
    have hs := BinaryRational.countedOperation_work .maximum 0 _ B (binaryZeroHeight B) hqH
    have hSum : (∑ r : Fin m,(rows r).2)≤m*((n+1)*binaryTaggedUnit B+n+1) := by
      simpa using Finset.sum_le_sum (fun r (_ : r∈Finset.univ) => (hr r).2)
    simp only [binaryVector_get_ofFn]
    simp only [List.length_ofFn] at hc
    unfold binaryStatisticsWorkBound
    dsimp only [rows,binaryTaggedUnit] at hc hq hs hSum
    omega
  · unfold binaryStatisticsWorkBound
    exact Nat.succ_le_of_lt (by positivity)

lemma binaryStatistics_cutoff_value (hm : 1≤m) (a : Fin m → Fin n → BinaryTaggedValue) :
    binaryTaggedValue (binaryStatistics hm a).cutoff=
      (countedStatistics hm (fun r i => binaryTaggedValue (a r i))).cutoff := by
  unfold binaryStatistics countedStatistics
  split_ifs with hn
  · simp only [binaryVector_get_ofFn]
    let v := fun r : Fin m => (countedBinaryTaggedRow hn (a r)).1
    have he := countedSelectionScan_value (β := (Lex (ℚ × ℚ))ᵒᵈ)
      binaryTaggedLex countedTaggedMin countedTaggedMin_value
      (v ⟨0,by omega⟩) (List.ofFn v)
    simp only [List.map_ofFn,Function.comp_def,v,binaryTaggedRow_value] at he
    exact congrArg ofLex he
  · simp only [binaryTaggedValue,BinaryRational.zero_value]

private lemma first_projection_monotone : Monotone (fun z : Lex (ℚ × ℚ) => (ofLex z).1) := by
  intro a b h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

lemma binaryStatistics_scale_value (hm : 1≤m) (a : Fin m → Fin n → BinaryTaggedValue) :
    (binaryStatistics hm a).scale.value=(countedStatistics hm (fun r i => binaryTaggedValue (a r i))).scale := by
  unfold binaryStatistics countedStatistics
  split_ifs with hn
  · simp only [binaryVector_get_ofFn]
    rw [BinaryRational.countedOperation_value,BinaryRational.applyOperation,BinaryRational.max_value,
      BinaryRational.zero_value,binaryQuantile_value]
    have hRow (r : Fin m) : (countedBinaryTaggedRow hn (a r)).1.1.value=
      (ofLex (countedFiniteMaximum hn (fun i => binaryTaggedLex (a r i))).1).1 :=
      congrArg (fun z : Lex (ℚ × ℚ) => (ofLex z).1) (binaryTaggedRow_value hn (a r))
    simp_rw [hRow]
    exact congrArg (max 0) (countedOrderStatistic_map (fun z : Lex (ℚ × ℚ) => (ofLex z).1)
      first_projection_monotone _ _)
  · exact BinaryRational.zero_value

lemma binaryStatistics_height (hm : 1≤m) (a : Fin m → Fin n → BinaryTaggedValue) (B : ℕ)
    (ha : ∀ r i,BinaryTaggedHeight B (a r i)) :
    BinaryTaggedHeight B (binaryStatistics hm a).cutoff ∧ RationalHeight (binaryStatistics hm a).scale.value B := by
  have h := countedStatistics_height hm (fun r i => binaryTaggedValue (a r i)) B ha
  have hc := binaryStatistics_cutoff_value hm a
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show (binaryStatistics hm a).cutoff.1.value=_ from h1]
    exact h.1
  · rw [show (binaryStatistics hm a).cutoff.2.value=_ from h2]
    exact h.2.1
  · rw [binaryStatistics_scale_value]
    exact h.2.2

end ProphetSecretary.Statistics.SharedPilot
