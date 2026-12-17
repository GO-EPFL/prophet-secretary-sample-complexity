import ProphetSecretary.Statistics.Implementation.SharedPilotCountedOnline
import ProphetSecretary.Analysis.RationalHeight

/-! # Exact rational shared-pilot preprocessing

The rational program has the same retained values, cutoff and scale as its
real interpretation. Selection changes no input heights; division by the
stored scale increases rational height by at most its additive height.
-/
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability ProphetSecretary.Statistics.Calibration ProphetSecretary.Analysis
variable {n m : ℕ}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

def rationalPairCast (z : ℚ × ℚ) : ℝ × ℝ := (z.1,z.2)
def rationalLexCast (z : Lex (ℚ × ℚ)) : Lex (ℝ × ℝ) := toLex (rationalPairCast (ofLex z))

lemma rationalLexCast_le (a b : Lex (ℚ × ℚ)) : rationalLexCast a≤rationalLexCast b ↔ a≤b := by
  rw [Prod.Lex.le_iff,Prod.Lex.le_iff]
  simp [rationalLexCast,rationalPairCast,Rat.cast_le,Rat.cast_lt]

lemma rationalLexCast_lt (a b : Lex (ℚ × ℚ)) : rationalLexCast a<rationalLexCast b ↔ a<b := by
  rw [lt_iff_not_ge,lt_iff_not_ge,rationalLexCast_le]

lemma countedStatistics_cutoff_ratCast (hm : 1≤m) (a : Fin m → Fin n → ℚ × ℚ) :
    (countedStatistics hm (fun r i => rationalPairCast (a r i))).cutoff=
      rationalPairCast (countedStatistics hm a).cutoff := by
  unfold countedStatistics
  split_ifs with hn
  · simp only [vector_get_ofFn]
    have hf : Monotone rationalLexCast := fun a b h => (rationalLexCast_le a b).mpr h
    have hRow (r : Fin m) : (countedFiniteMaximum hn (fun i => toLex (rationalPairCast (a r i)))).1=
        rationalLexCast (countedFiniteMaximum hn (fun i => toLex (a r i))).1 :=
      countedFiniteMaximum_map rationalLexCast hf hn _
    simp_rw [hRow]
    exact congrArg ofLex (countedFiniteMinimum_map rationalLexCast hf (by omega : 0<m) _)
  · norm_num [rationalPairCast]

lemma countedStatistics_scale_ratCast (hm : 1≤m) (a : Fin m → Fin n → ℚ × ℚ) :
    (countedStatistics hm (fun r i => rationalPairCast (a r i))).scale=
      ((countedStatistics hm a).scale:ℝ) := by
  unfold countedStatistics
  split_ifs with hn
  · simp only [vector_get_ofFn]
    have hf : Monotone rationalLexCast := fun a b h => (rationalLexCast_le a b).mpr h
    have hRow (r : Fin m) : (countedFiniteMaximum hn (fun i => toLex (rationalPairCast (a r i)))).1=
        rationalLexCast (countedFiniteMaximum hn (fun i => toLex (a r i))).1 :=
      countedFiniteMaximum_map rationalLexCast hf hn _
    simp_rw [hRow]
    have hSort := countedOrderStatistic_map rationalLexCast hf
      (⟨scaleRank m-1,by have hp := scaleRank_pos hm; have hl := scaleRank_le hm; omega⟩ : Fin m)
      (fun r => (countedFiniteMaximum hn (fun i => toLex (a r i))).1)
    simp only [Function.comp_def] at hSort
    rw [hSort]
    simp [rationalLexCast,rationalPairCast,Rat.cast_max]
  · exact Rat.cast_zero.symm

lemma countedRetain_ratCast (t z : ℚ × ℚ) :
    countedRetain (rationalPairCast t) (rationalPairCast z)=((countedRetain t z:ℚ):ℝ) := by
  unfold countedRetain
  have h : ((toLex (rationalPairCast t) : Lex (ℝ × ℝ))<toLex (rationalPairCast z)) ↔
      (toLex t : Lex (ℚ × ℚ))<toLex z := by
    simpa [rationalLexCast] using rationalLexCast_lt (toLex t) (toLex z)
  by_cases hp : (toLex t : Lex (ℚ × ℚ))<toLex z
  · rw [if_pos hp,if_pos (h.mpr hp)]
    rfl
  · rw [if_neg hp,if_neg (mt h.mp hp),Rat.cast_zero]

lemma countedUnitDisplay_ratCast (H : ℚ) (t z : ℚ × ℚ) :
    (countedUnitDisplay (H:ℝ) (rationalPairCast t) (rationalPairCast z)).1=
      ((countedUnitDisplay H t z).1:ℝ) := by
  simp only [countedUnitDisplay,countedRetain_ratCast,Rat.cast_max,Rat.cast_zero,Rat.cast_min,Rat.cast_one,Rat.cast_div]

lemma countedPrepare_cutoff_ratCast (hm : 1≤m) (a : Fin m → Fin n → ℚ × ℚ)
    (x : Fin (2*m) → Fin n → ℚ × ℚ) :
    (countedPrepare hm (fun r i => rationalPairCast (a r i)) (fun r i => rationalPairCast (x r i))).cutoff=
      rationalPairCast (countedPrepare hm a x).cutoff := countedStatistics_cutoff_ratCast hm a

lemma countedPrepare_scale_ratCast (hm : 1≤m) (a : Fin m → Fin n → ℚ × ℚ)
    (x : Fin (2*m) → Fin n → ℚ × ℚ) :
    (countedPrepare hm (fun r i => rationalPairCast (a r i)) (fun r i => rationalPairCast (x r i))).scale=
      ((countedPrepare hm a x).scale:ℝ) := countedStatistics_scale_ratCast hm a

lemma countedPrepare_displayed_ratCast (hm : 1≤m) (a : Fin m → Fin n → ℚ × ℚ)
    (x : Fin (2*m) → Fin n → ℚ × ℚ) (i : Fin n) (r : Fin (2*m)) :
    (countedPrepare hm (fun r i => rationalPairCast (a r i)) (fun r i => rationalPairCast (x r i))).displayed i r=
      ((countedPrepare hm a x).displayed i r:ℝ) := by
  simp only [countedPrepare,vector_get_ofFn,countedStatistics_cutoff_ratCast,countedStatistics_scale_ratCast]
  rw [show (128:ℝ)*((countedStatistics hm a).scale:ℝ)=((128*(countedStatistics hm a).scale:ℚ):ℝ) by push_cast; rfl]
  exact countedUnitDisplay_ratCast _ _ _

lemma countedStatistics_cutoff_mem {K : Type*} [Field K] [LinearOrder K]
    (hm : 1≤m) (a : Fin m → Fin n → K × K) :
    (countedStatistics hm a).cutoff=(0,0) ∨ ∃ r i,(countedStatistics hm a).cutoff=a r i := by
  unfold countedStatistics
  split_ifs with hn
  · right
    simp only [vector_get_ofFn]
    obtain ⟨r,hr⟩ := countedFiniteMinimum_attained (by omega : 0<m)
      (fun r => (countedFiniteMaximum hn (fun i => toLex (a r i))).1)
    obtain ⟨i,hi⟩ := countedFiniteMaximum_attained hn (fun i => toLex (a r i))
    exact ⟨r,i,congrArg ofLex (hr.trans hi)⟩
  · exact Or.inl rfl

lemma countedStatistics_scale_mem {K : Type*} [Field K] [LinearOrder K]
    (hm : 1≤m) (a : Fin m → Fin n → K × K) :
    (countedStatistics hm a).scale=0 ∨ ∃ r i,(countedStatistics hm a).scale=max 0 (a r i).1 := by
  unfold countedStatistics
  split_ifs with hn
  · right
    simp only [vector_get_ofFn,countedOrderStatistic_value]
    obtain ⟨r,hr⟩ := sampleOrderStatistic_eq_coordinate (scaleRank m-1+1) (by omega)
      (by simp only [Fintype.card_fin]; have hp := scaleRank_pos hm; have hl := scaleRank_le hm; omega)
      (fun r => (countedFiniteMaximum hn (fun i => toLex (a r i))).1)
    obtain ⟨i,hi⟩ := countedFiniteMaximum_attained hn (fun i => toLex (a r i))
    exact ⟨r,i,congrArg (fun z : Lex (K × K) => max 0 (ofLex z).1) (hr.trans hi)⟩
  · exact Or.inl rfl

lemma countedStatistics_height (hm : 1≤m) (a : Fin m → Fin n → ℚ × ℚ) (B : ℕ)
    (h : ∀ r i,RationalHeight (a r i).1 B ∧ RationalHeight (a r i).2 B) :
    RationalHeight (countedStatistics hm a).cutoff.1 B ∧ RationalHeight (countedStatistics hm a).cutoff.2 B ∧
      RationalHeight (countedStatistics hm a).scale B := by
  have hZero := rationalHeight_zero.mono (Nat.zero_le B)
  have hCut : RationalHeight (countedStatistics hm a).cutoff.1 B ∧ RationalHeight (countedStatistics hm a).cutoff.2 B := by
    rcases countedStatistics_cutoff_mem hm a with hz | ⟨r,i,hi⟩
    · rw [hz]
      exact ⟨hZero,hZero⟩
    · rw [hi]
      exact h r i
  refine ⟨hCut.1,hCut.2,?_⟩
  rcases countedStatistics_scale_mem hm a with hz | ⟨r,i,hi⟩
  · rw [hz]
    exact hZero
  · rw [hi]
    simpa only [Nat.max_self] using hZero.max (h r i).1

lemma countedUnitDisplay_height (H : ℚ) (t z : ℚ × ℚ) {B S : ℕ}
    (hH : RationalHeight H S) (hz : RationalHeight z.1 B) :
    RationalHeight (countedUnitDisplay H t z).1 (B+S) := by
  have hRetain : RationalHeight (countedRetain t z) B := by
    unfold countedRetain
    split_ifs
    · exact hz
    · exact rationalHeight_zero.mono (Nat.zero_le B)
  have hh := rationalHeight_zero.max (rationalHeight_one.min (hRetain.div hH))
  simpa only [countedUnitDisplay,Nat.zero_max] using hh

/-- Every stored display has height at most `8+2B`, on every input. -/
theorem countedPrepare_height (hm : 1≤m) (a : Fin m → Fin n → ℚ × ℚ)
    (x : Fin (2*m) → Fin n → ℚ × ℚ) (B : ℕ)
    (ha : ∀ r i,RationalHeight (a r i).1 B ∧ RationalHeight (a r i).2 B)
    (hx : ∀ r i,RationalHeight (x r i).1 B) :
    (RationalHeight (countedPrepare hm a x).cutoff.1 B ∧ RationalHeight (countedPrepare hm a x).cutoff.2 B) ∧
      RationalHeight (countedPrepare hm a x).scale B ∧
      ∀ i r,RationalHeight ((countedPrepare hm a x).displayed i r) (8+2*B) := by
  have hs := countedStatistics_height hm a B ha
  refine ⟨⟨hs.1,hs.2.1⟩,hs.2.2,?_⟩
  intro i r
  simp only [countedPrepare,vector_get_ofFn]
  have h128 : RationalHeight (128:ℚ) 8 := rationalHeight_natCast 128 8 (by decide)
  have h := countedUnitDisplay_height (128*(countedStatistics hm a).scale) (countedStatistics hm a).cutoff (x r i)
    (h128.mul hs.2.2) (hx r i)
  convert h using 1
  omega

def rationalHistoryCast {T : Type*} (hist : ValueHistory n T ℚ) : ValueHistory n T ℝ :=
  fun i => (hist i).map (fun a => (a.1,(a.2:ℝ)))

lemma countedHistoryDisplay_ratCast {T : Type*} (H : ℚ) (cutoff : ℚ × ℚ) (tags : Fin n → ℚ)
    (hist : ValueHistory n T ℚ) :
    rationalHistoryCast (countedHistoryDisplay H cutoff tags hist).1=
      (countedHistoryDisplay (H:ℝ) (rationalPairCast cutoff) (fun i => (tags i:ℝ)) (rationalHistoryCast hist)).1 := by
  funext i
  simp only [rationalHistoryCast,countedHistoryDisplay_value]
  cases he : hist i with
  | none => rfl
  | some a =>
    simpa only [Option.map_some,rationalPairCast] using congrArg (fun y : ℝ => some (a.1,y))
      (countedUnitDisplay_ratCast H cutoff (a.2,tags i)).symm

/-- Rational interpretation commutes with the outer online program for
any already-checked inner callback and any arrival-label type. -/
theorem countedOnline_ratCast {T : Type*} (q : CountedPreparation ℚ n m) (r : CountedPreparation ℝ n m)
    (hCut : r.cutoff=rationalPairCast q.cutoff) (hScale : r.scale=(q.scale:ℝ))
    (tags : Fin n → ℚ) (F : T → Fin n → ℚ → ValueHistory n T ℚ → Bool × ℕ)
    (G : T → Fin n → ℝ → ValueHistory n T ℝ → Bool × ℕ)
    (hFG : ∀ t i (x : ℚ) H,(G t i (x:ℝ) (rationalHistoryCast H)).1=(F t i x H).1)
    (t : T) (i : Fin n) (x : ℚ) (hist : ValueHistory n T ℚ) :
    (countedOnline r (fun i => (tags i:ℝ)) G t i (x:ℝ) (rationalHistoryCast hist)).1=
      (countedOnline q tags F t i x hist).1 := by
  unfold countedOnline
  rw [hCut,hScale]
  have hZero : (q.scale:ℝ)=0 ↔ q.scale=0 := Rat.cast_eq_zero
  simp only [hZero]
  split_ifs
  · dsimp only
    have hD : countedRetain (rationalPairCast q.cutoff) ((x:ℝ),(tags i:ℝ))=
        ((countedRetain q.cutoff (x,tags i):ℚ):ℝ) := countedRetain_ratCast q.cutoff (x,tags i)
    rw [hD]
    simp only [Rat.cast_pos]
  · dsimp only
    rw [show (128:ℝ)*(q.scale:ℝ)=((128*q.scale:ℚ):ℝ) by push_cast; rfl]
    have hD : (countedUnitDisplay ((128*q.scale:ℚ):ℝ) (rationalPairCast q.cutoff) ((x:ℝ),(tags i:ℝ))).1=
        ((countedUnitDisplay (128*q.scale) q.cutoff (x,tags i)).1:ℝ) :=
      countedUnitDisplay_ratCast (128*q.scale) q.cutoff (x,tags i)
    rw [hD,← countedHistoryDisplay_ratCast]
    exact hFG t i _ _

end ProphetSecretary.Statistics.SharedPilot
