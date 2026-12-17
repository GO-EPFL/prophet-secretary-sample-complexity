import ProphetSecretary.Statistics.Implementation.SharedPilotCountedPreparation

/-! # Online use of the stored shared-pilot transformation

Only observed values are transformed. Arrival labels and the presence of zero
observations are preserved. The inner callback receives no outer tag array.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model
variable {n m : ℕ}

private lemma vector_get_ofFn {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

section Arithmetic
variable {K T : Type*} [Field K] [LinearOrder K]

abbrev ValueHistory (n : ℕ) (T K : Type*) := Fin n → Option (T × K)

def countedHistoryDisplay (H : K) (cutoff : K × K) (tags : Fin n → K)
    (hist : ValueHistory n T K) : ValueHistory n T K × ℕ :=
  let data := Vector.ofFn fun i => match hist i with
    | none => (none,2)
    | some (t,x) => let d := countedUnitDisplay H cutoff (x,tags i); (some (t,d.1),d.2+3)
  (fun i => (data.get i).1,(∑ i : Fin n,(data.get i).2)+3)

lemma countedHistoryDisplay_work (H : K) (cutoff : K × K) (tags : Fin n → K)
    (hist : ValueHistory n T K) : (countedHistoryDisplay H cutoff tags hist).2≤15*n+3 := by
  unfold countedHistoryDisplay
  dsimp only
  simp only [vector_get_ofFn]
  have h (i : Fin n) : (match hist i with
      | none => (none,2)
      | some (t,x) => let d := countedUnitDisplay H cutoff (x,tags i); (some (t,d.1),d.2+3)).2≤(15:ℕ) := by
    cases hist i <;> norm_num [countedUnitDisplay]
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => h i)
  simpa [Nat.mul_comm] using Nat.add_le_add_right hs 3

def countedOnline (prep : CountedPreparation K n m) (tags : Fin n → K)
    (inner : T → Fin n → K → ValueHistory n T K → Bool × ℕ)
    (t : T) (i : Fin n) (x : K) (hist : ValueHistory n T K) : Bool × ℕ :=
  if prep.scale=0 then (decide (0<countedRetain prep.cutoff (x,tags i)),6)
  else
    let d := countedUnitDisplay (128*prep.scale) prep.cutoff (x,tags i)
    let h := countedHistoryDisplay (128*prep.scale) prep.cutoff tags hist
    let a := inner t i d.1 h.1
    (a.1,d.2+h.2+a.2+4)

lemma countedOnline_work (prep : CountedPreparation K n m) (tags : Fin n → K)
    (inner : T → Fin n → K → ValueHistory n T K → Bool × ℕ) (W : ℕ)
    (hInner : ∀ t i x H,(inner t i x H).2≤W)
    (t : T) (i : Fin n) (x : K) (hist : ValueHistory n T K) :
    (countedOnline prep tags inner t i x hist).2≤W+15*n+20 := by
  unfold countedOnline
  split_ifs
  · omega
  · have hh := countedHistoryDisplay_work (128*prep.scale) prep.cutoff tags hist
    have hF := hInner t i (countedUnitDisplay (128*prep.scale) prep.cutoff (x,tags i)).1
      (countedHistoryDisplay (128*prep.scale) prep.cutoff tags hist).1
    dsimp only [countedUnitDisplay] at hF ⊢
    omega

lemma countedHistoryDisplay_value (H : K) (cutoff : K × K) (tags : Fin n → K)
    (hist : ValueHistory n T K) :
    (countedHistoryDisplay H cutoff tags hist).1=
      fun i => (hist i).map (fun a => (a.1,(countedUnitDisplay H cutoff (a.2,tags i)).1)) := by
  funext i
  simp only [countedHistoryDisplay,vector_get_ofFn]
  cases hist i <;> rfl

lemma countedHistoryDisplay_isSome (H : K) (cutoff : K × K) (tags : Fin n → K)
    (hist : ValueHistory n T K) (i : Fin n) :
    ((countedHistoryDisplay H cutoff tags hist).1 i).isSome=(hist i).isSome := by
  rw [countedHistoryDisplay_value]
  change ((hist i).map _).isSome=(hist i).isSome
  cases hist i <;> rfl
end Arithmetic

lemma countedHistoryDisplay_real_value (H : ℝ) (cutoff : ℝ × ℝ) (tags : Fin n → ℝ) (hist : History n) :
    (countedHistoryDisplay H cutoff tags hist).1=
      mapHistoryValuesBy (fun i x => unitDisplay H (retainAboveTag cutoff (x,tags i))) hist := by
  rw [countedHistoryDisplay_value]
  funext i
  simp only [mapHistoryValuesBy,mapObservationValues,countedUnitDisplay_value]
  cases hist i <;> rfl

/-- Any checked implementation of the bounded callback can be installed in
the stored outer program. The equality is pathwise, including zero scales. -/
theorem countedOnline_eq_policy (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L)
    (F : ℝ → Fin n → ℝ → History n → Bool × ℕ)
    (hF : ∀ t i x H,(F t i x H).1=L.policy.decide ((prepareInput hm L p).displayed,innerSeed L p) t i x H)
    (t : ℝ) (i : Fin n) (x : ℝ) (hist : History n) :
    (countedOnline (prepareInput hm L p) (onlineTags L p) F t i x hist).1=(policy hm L).decide p t i x hist := by
  unfold countedOnline
  rw [prepareInput_scale,prepareInput_cutoff]
  by_cases hs : scaleAt hm L p=0
  · simp only [countedRetain_value,policy,hs,Policy.pullbackValuesBy,firstPositiveRule,retainedObservation]
    rfl
  · simp only [policy,hs,Policy.pullbackValuesBy]
    rw [hF,prepareInput_displayed,countedUnitDisplay_value,countedHistoryDisplay_real_value]
    rfl

/-- The actual learner has exactly the same online decisions as its stored
outer program, after its causal training scan has supplied the reservoir. -/
theorem countedOnline_eq_learner (hm : 1≤m) (L : Learner n (2*m)) (p : Input m L)
    (F : ℝ → Fin n → ℝ → History n → Bool × ℕ)
    (hF : ∀ t i x H,(F t i x H).1=L.policy.decide ((prepareInput hm L p).displayed,innerSeed L p) t i x H)
    (t : ℝ) (i : Fin n) (x : ℝ) (hist : History n) :
    (countedOnline (prepareInput hm L p) (onlineTags L p) F t i x hist).1=(learner hm L).policy.decide p t i x hist := by
  rw [learner_decide]
  exact countedOnline_eq_policy hm L p F hF t i x hist

end ProphetSecretary.Statistics.SharedPilot
