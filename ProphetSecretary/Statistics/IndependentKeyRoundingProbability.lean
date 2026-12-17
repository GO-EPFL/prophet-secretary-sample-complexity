import ProphetSecretary.Statistics.IndependentKeyRounding

/-! # The discrete mismatch probability of rounded keys -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n : ℕ}

noncomputable def keyCoinRoundingEvent (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) : Set (IndependentKeySeed n) :=
  {s | ∃ i∈A, decide (s.1 i≤4*p i/(1+4*p i))≠
    decide (uniformGridRound N hN (s.1 i)≤4*p i/(1+4*p i))}

noncomputable def keyCollisionRoundingEvent (A : Finset (Fin n)) (N : ℕ) (hN : 0<N) :
    Set (IndependentKeySeed n) :=
  {s | ¬Set.InjOn (fun i => uniformGridIndex N hN (s.2 i)) A}

lemma measurableSet_keyCoinRoundingEvent (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) : MeasurableSet (keyCoinRoundingEvent A p N hN) := by
  simp only [keyCoinRoundingEvent,Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i∈A
  · simp only [hi,true_and]
    exact measurableSet_decide_disagreement _ _
      (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const)
      (measurableSet_le ((measurable_uniformGridRound N hN).comp
        ((measurable_pi_apply i).comp measurable_fst)) measurable_const)
  · simp only [hi,false_and,Set.setOf_false]
    exact MeasurableSet.empty

lemma measurableSet_keyCollisionRoundingEvent (A : Finset (Fin n)) (N : ℕ) (hN : 0<N) :
    MeasurableSet (keyCollisionRoundingEvent A N hN) :=
  (Set.to_countable {u : Fin n → Fin N | ¬Set.InjOn u A}).measurableSet.preimage
    ((measurePreserving_gridIndexVector n N hN).measurable.comp measurable_snd)

lemma keyCoinRoundingEvent_probability (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) :
    (independentKeySeedLaw n).real (keyCoinRoundingEvent A p N hN)≤(A.card:ℝ)/N := by
  let E : Set (Fin n → ℝ) := {u | ∃ i∈A,decide (u i≤4*p i/(1+4*p i))≠
    decide (uniformGridRound N hN (u i)≤4*p i/(1+4*p i))}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i∈A
    · simp only [hi,true_and]
      exact measurableSet_decide_disagreement _ _
        (measurableSet_le (measurable_pi_apply i) measurable_const)
        (measurableSet_le ((measurable_uniformGridRound N hN).comp (measurable_pi_apply i)) measurable_const)
    · simp only [hi,false_and,Set.setOf_false]
      exact MeasurableSet.empty

  have h := (measurePreserving_fst : MeasurePreserving Prod.fst
    (independentKeySeedLaw n) (Instance.clocksLaw n)).hasLaw.measureReal_eq hE
  exact h.le.trans (rounded_vector_comparison_probability A (fun i => 4*p i/(1+4*p i)) N hN)

lemma keyCollisionRoundingEvent_probability (A : Finset (Fin n)) (N : ℕ) (hN : 0<N) :
    (independentKeySeedLaw n).real (keyCollisionRoundingEvent A N hN)≤(A.card:ℝ)^2/N := by
  let E : Fin n → Fin n → Set (IndependentKeySeed n) :=
    fun i j => {s | i≠j ∧ uniformGridIndex N hN (s.2 i)=uniformGridIndex N hN (s.2 j)}
  have hEach (i j : Fin n) : (independentKeySeedLaw n).real (E i j)≤1/(N:ℝ) := by
    by_cases hij : i=j
    · subst j
      simp only [E,ne_eq,not_true_eq_false,false_and,Set.setOf_false,measureReal_empty]
      positivity
    · have hm : MeasurableSet {u : Fin n → Fin N | u i=u j} := (Set.to_countable _).measurableSet
      have hp := (measurePreserving_gridIndexVector n N hN).comp
        (measurePreserving_snd : MeasurePreserving Prod.snd (independentKeySeedLaw n) (Instance.clocksLaw n))
      have he := hp.hasLaw.measureReal_eq hm
      change (independentKeySeedLaw n).real {s | i≠j ∧ uniformGridIndex N hN (s.2 i)=uniformGridIndex N hN (s.2 j)}≤_
      have hset : {s : IndependentKeySeed n | i≠j ∧ uniformGridIndex N hN (s.2 i)=uniformGridIndex N hN (s.2 j)}=
          {s : IndependentKeySeed n | uniformGridIndex N hN (s.2 i)=uniformGridIndex N hN (s.2 j)} := by
        ext s
        exact ⟨fun h => h.2,fun h => ⟨hij,h⟩⟩
      rw [hset]
      exact he.le.trans (gridIndex_pair_collision hN i j hij).le
  have hCover : keyCollisionRoundingEvent A N hN=⋃ i∈A,⋃ j∈A,E i j := by
    ext s
    simp only [keyCollisionRoundingEvent,Set.mem_setOf_eq,Set.mem_iUnion,E]
    constructor
    · intro h
      simp only [Set.InjOn,not_forall] at h
      obtain ⟨i,hi,j,hj,he,hne⟩ := h
      exact ⟨i,hi,j,hj,hne,he⟩
    · rintro ⟨i,hi,j,hj,hne,he⟩ hinj
      exact hne (hinj hi hj he)
  rw [hCover]
  calc
    _ ≤ ∑ i∈A,(independentKeySeedLaw n).real (⋃ j∈A,E i j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i∈A,∑ j∈A,(independentKeySeedLaw n).real (E i j) :=
      Finset.sum_le_sum (fun i _ => measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _i∈A,∑ _j∈A,1/(N:ℝ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hEach i j))
    _ = _ := by simp [nsmul_eq_mul,pow_two]; ring

lemma keyRoundingEvent_probability (A : Finset (Fin n)) (p : Fin n → ℝ) (N : ℕ) (hN : 0<N) :
    (independentKeySeedLaw n).real (keyCoinRoundingEvent A p N hN ∪ keyCollisionRoundingEvent A N hN)≤
      ((A.card:ℝ)+1)^2/N := by
  refine (measureReal_union_le _ _).trans ((add_le_add
    (keyCoinRoundingEvent_probability A p N hN) (keyCollisionRoundingEvent_probability A N hN)).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  nlinarith [show (0:ℝ)≤A.card from Nat.cast_nonneg A.card]

lemma keyRoundingEvent_discrete_eq (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) (s : IndependentKeySeed n)
    (hs : s∉keyCoinRoundingEvent A p N hN ∪ keyCollisionRoundingEvent A N hN) :
    ((independentKeyTransition A p s.1 s.2).1,(independentKeyTransition A p s.1 s.2).2.2)=
      ((independentKeyTransition A p (independentKeyRoundSeed N hN s).1 (independentKeyRoundSeed N hN s).2).1,
       (independentKeyTransition A p (independentKeyRoundSeed N hN s).1 (independentKeyRoundSeed N hN s).2).2.2) := by
  apply independentKeyTransition_discrete_round_eq A p N hN s
  · intro i hi
    apply decide_eq_decide.mp
    by_contra h
    exact hs (Or.inl ⟨i,hi,h⟩)
  · exact Classical.not_not.mp (fun h => hs (Or.inr h))

end ProphetSecretary.Statistics
