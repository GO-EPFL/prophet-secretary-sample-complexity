import ProphetSecretary.Model.ContinuationTransport
import ProphetSecretary.Model.ZeroSimulation

/-!
# Earlier and later acceptances

Each rule simulates two policies using only the observed history. The
later rule waits to the terminal time when either simulation never accepts.
-/
open MeasureTheory Set
open ProphetSecretary.Model.ZeroSimulation
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed OtherSeed : Type*}

noncomputable def Policy.acceptedInPast (π : Policy Seed n) (r : Seed) (H : History n) : Prop :=
  ∃ j, H j ≠ none ∧ π.decide r (observationTime (H j)) j (observationValue (H j))
    (truncateHistory H (observationTime (H j)))=true

noncomputable def Policy.earlier (π : Policy Seed n) (ρ : Policy OtherSeed n) : Policy (Seed × OtherSeed) n :=
  ⟨fun r t i x H => π.decide r.1 t i x H || ρ.decide r.2 t i x H⟩

noncomputable def Policy.later (π : Policy Seed n) (ρ : Policy OtherSeed n) : Policy (Seed × OtherSeed) n :=
  ⟨fun r t i x H =>
    (π.decide r.1 t i x H && (ρ.decide r.2 t i x H || Decidable.decide (ρ.acceptedInPast r.2 H))) ||
      (ρ.decide r.2 t i x H && Decidable.decide (π.acceptedInPast r.1 H))⟩

lemma Policy.acceptedInPast_history (π : Policy Seed n) (r : Seed) (x u : Fin n → ℝ) (t : ℝ) :
    π.acceptedInPast r (history Finset.univ x u t) ↔
      ∃ j∈π.accepted r Finset.univ x u, u j<t := by
  constructor
  · rintro ⟨j,hj,ha⟩
    have ht : u j<t := by
      by_contra h
      simp only [history,Finset.mem_univ,true_and,if_neg h] at hj
      exact hj rfl
    have he : history Finset.univ x u t j=some (u j,x j) := by simp [history,ht]
    rw [he] at ha
    simp only [observationTime,observationValue,Option.elim_some] at ha
    rw [truncateHistory_history x u ht.le] at ha
    exact ⟨j,((π.mem_accepted r _ x u j).mpr ⟨Finset.mem_univ _,ha⟩),ht⟩
  · rintro ⟨j,hj,ht⟩
    have he : history Finset.univ x u t j=some (u j,x j) := by simp [history,ht]
    refine ⟨j,by rw [he]; exact Option.some_ne_none _,?_⟩
    rw [he]
    simp only [observationTime,observationValue,Option.elim_some]
    rw [truncateHistory_history x u ht.le]
    exact ((π.mem_accepted r _ x u j).mp hj).2

lemma Policy.earlier_accepted (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (r : Seed) (s : OtherSeed) (x u : Fin n → ℝ) :
    (π.earlier ρ).accepted (r,s) Finset.univ x u =
      π.accepted r Finset.univ x u ∪ ρ.accepted s Finset.univ x u := by
  ext i
  simp [Policy.mem_accepted,Policy.action,Policy.earlier,Bool.or_eq_true]

lemma Policy.earlier_stoppingTime (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (r : Seed) (s : OtherSeed) (x u : Fin n → ℝ) :
    (π.earlier ρ).stoppingTime (r,s) Finset.univ x u =
      min (π.stoppingTime r Finset.univ x u) (ρ.stoppingTime s Finset.univ x u) := by
  apply le_antisymm
  · apply le_min
    · apply Finset.le_min'
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (π.earlier ρ).stoppingTime_le_one _ _ _ _
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        exact (π.earlier ρ).stoppingTime_le_of_accepted _ _ _ _ i (by rw [π.earlier_accepted]; exact Finset.mem_union_left _ hi)
    · apply Finset.le_min'
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (π.earlier ρ).stoppingTime_le_one _ _ _ _
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        exact (π.earlier ρ).stoppingTime_le_of_accepted _ _ _ _ i (by rw [π.earlier_accepted]; exact Finset.mem_union_right _ hi)
  · apply ((π.earlier ρ).le_stoppingTime_iff _ _ _ _ _).mpr
    refine ⟨(min_le_left _ _).trans (π.stoppingTime_le_one _ _ _ _),?_⟩
    intro j hj
    rw [π.earlier_accepted] at hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact (min_le_left _ _).trans (π.stoppingTime_le_of_accepted _ _ _ _ _ hj)
    · exact (min_le_right _ _).trans (ρ.stoppingTime_le_of_accepted _ _ _ _ _ hj)

lemma Policy.later_mem_accepted (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (r : Seed) (s : OtherSeed) (x u : Fin n → ℝ) (i : Fin n) :
    i∈(π.later ρ).accepted (r,s) Finset.univ x u ↔
      (i∈π.accepted r Finset.univ x u ∧
        (i∈ρ.accepted s Finset.univ x u ∨ ∃ j∈ρ.accepted s Finset.univ x u,u j<u i)) ∨
      (i∈ρ.accepted s Finset.univ x u ∧ ∃ j∈π.accepted r Finset.univ x u,u j<u i) := by
  simp only [Policy.mem_accepted,Finset.mem_univ,true_and,Policy.action,Policy.later,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Policy.acceptedInPast_history]

lemma Policy.later_stoppingTime (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (r : Seed) (s : OtherSeed) (x u : Fin n → ℝ) (hu : Function.Injective u) :
    (π.later ρ).stoppingTime (r,s) Finset.univ x u =
      max (π.stoppingTime r Finset.univ x u) (ρ.stoppingTime s Finset.univ x u) := by
  apply le_antisymm
  · rcases π.stoppingTime_eq_one_or_selects r Finset.univ x u with hp | ⟨i,hi⟩
    · rw [hp,max_eq_left (ρ.stoppingTime_le_one _ _ _ _)]
      exact (π.later ρ).stoppingTime_le_one _ _ _ _
    · rcases ρ.stoppingTime_eq_one_or_selects s Finset.univ x u with hρ | ⟨j,hj⟩
      · rw [hρ,max_eq_right (π.stoppingTime_le_one _ _ _ _)]
        exact (π.later ρ).stoppingTime_le_one _ _ _ _
      · rcases le_total (u i) (u j) with hij | hji
        · rw [← hi.2,← hj.2,max_eq_right hij]
          apply (π.later ρ).stoppingTime_le_of_accepted _ _ _ _ j
          rw [π.later_mem_accepted]
          rcases eq_or_lt_of_le hij with he | he
          · have h := hu he
            subst j
            exact Or.inl ⟨hi.1,Or.inl hj.1⟩
          · exact Or.inr ⟨hj.1,i,hi.1,he⟩
        · rw [← hi.2,← hj.2,max_eq_left hji]
          apply (π.later ρ).stoppingTime_le_of_accepted _ _ _ _ i
          rw [π.later_mem_accepted]
          rcases eq_or_lt_of_le hji with he | he
          · have h := hu he
            subst j
            exact Or.inl ⟨hi.1,Or.inl hj.1⟩
          · exact Or.inl ⟨hi.1,Or.inr ⟨j,hj.1,he⟩⟩
  · apply ((π.later ρ).le_stoppingTime_iff _ _ _ _ _).mpr
    refine ⟨max_le (π.stoppingTime_le_one _ _ _ _) (ρ.stoppingTime_le_one _ _ _ _),?_⟩
    intro i hi
    rw [π.later_mem_accepted] at hi
    rcases hi with ⟨hi,hiρ | ⟨j,hj,hji⟩⟩ | ⟨hi,⟨j,hj,hji⟩⟩
    · exact max_le (π.stoppingTime_le_of_accepted _ _ _ _ _ hi) (ρ.stoppingTime_le_of_accepted _ _ _ _ _ hiρ)
    · exact max_le (π.stoppingTime_le_of_accepted _ _ _ _ _ hi) ((ρ.stoppingTime_le_of_accepted _ _ _ _ _ hj).trans hji.le)
    · exact max_le ((π.stoppingTime_le_of_accepted _ _ _ _ _ hj).trans hji.le) (ρ.stoppingTime_le_of_accepted _ _ _ _ _ hi)

lemma Policy.reward_eq_of_stoppingTime_eq (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (r : Seed) (s : OtherSeed) (x u : Fin n → ℝ) (hu : Function.Injective u)
    (hu1 : ∀ i,u i<1)
    (ht : π.stoppingTime r Finset.univ x u=ρ.stoppingTime s Finset.univ x u) :
    π.reward r Finset.univ x u=ρ.reward s Finset.univ x u := by
  rcases π.stoppingTime_eq_one_or_selects r Finset.univ x u with hp | ⟨i,hi⟩
  · have hρ : ρ.stoppingTime s Finset.univ x u=1 := ht.symm.trans hp
    have hnone (η : Policy Seed n) (z : Seed) (hη : η.stoppingTime z Finset.univ x u=1) :
        η.reward z Finset.univ x u=0 := by
      apply η.reward_eq_zero_of_no_selection
      intro j hj
      exact (ne_of_lt (hu1 j)) (hj.2.trans hη)
    rw [hnone π r hp]
    apply Eq.symm
    apply ρ.reward_eq_zero_of_no_selection
    intro j hj
    exact (ne_of_lt (hu1 j)) (hj.2.trans hρ)
  · rcases ρ.stoppingTime_eq_one_or_selects s Finset.univ x u with hρ | ⟨j,hj⟩
    · have he : u i=1 := hi.2.trans (ht.trans hρ)
      exact False.elim ((ne_of_lt (hu1 i)) he)
    · have hij : i=j := hu (hi.2.trans (ht.trans hj.2.symm))
      rw [π.reward_eq_of_selects r Finset.univ x u hu hi,
        ρ.reward_eq_of_selects s Finset.univ x u hu hj,hij]

lemma Policy.orderedPair_reward_sum (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (r : Seed) (s : OtherSeed) (x u : Fin n → ℝ) (hu : Function.Injective u)
    (hu1 : ∀ i,u i<1) :
    (π.earlier ρ).reward (r,s) Finset.univ x u+(π.later ρ).reward (r,s) Finset.univ x u=
      π.reward r Finset.univ x u+ρ.reward s Finset.univ x u := by
  rcases le_total (π.stoppingTime r Finset.univ x u) (ρ.stoppingTime s Finset.univ x u) with h | h
  · have he := (π.earlier_stoppingTime ρ r s x u).trans (min_eq_left h)
    have hl := (π.later_stoppingTime ρ r s x u hu).trans (max_eq_right h)
    rw [(π.earlier ρ).reward_eq_of_stoppingTime_eq π (r,s) r x u hu hu1 he,
      (π.later ρ).reward_eq_of_stoppingTime_eq ρ (r,s) s x u hu hu1 hl]
  · have he := (π.earlier_stoppingTime ρ r s x u).trans (min_eq_right h)
    have hl := (π.later_stoppingTime ρ r s x u hu).trans (max_eq_left h)
    rw [(π.earlier ρ).reward_eq_of_stoppingTime_eq ρ (r,s) s x u hu hu1 he,
      (π.later ρ).reward_eq_of_stoppingTime_eq π (r,s) r x u hu hu1 hl,add_comm]

lemma Policy.orderedPair_duration_difference (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (r : Seed) (s : OtherSeed) (x u : Fin n → ℝ) (hu : Function.Injective u) :
    (π.later ρ).stoppingTime (r,s) Finset.univ x u-(π.earlier ρ).stoppingTime (r,s) Finset.univ x u=
      |π.stoppingTime r Finset.univ x u-ρ.stoppingTime s Finset.univ x u| := by
  rw [π.later_stoppingTime ρ r s x u hu,π.earlier_stoppingTime ρ r s x u,max_sub_min_eq_abs,abs_sub_comm]

section Measurability
variable [MeasurableSpace Seed] [MeasurableSpace OtherSeed]

lemma Policy.measurableSet_acceptedInPast (π : Policy Seed n) (hπ : π.IsMeasurable) :
    MeasurableSet {q : Seed × History n | π.acceptedInPast q.1 q.2} := by
  unfold Policy.acceptedInPast
  simp only [setOf_exists]
  apply MeasurableSet.iUnion
  intro j
  have hT : Measurable (fun q : Seed × History n => observationTime (q.2 j)) :=
    measurable_observationTime.comp ((measurable_pi_apply j).comp measurable_snd)
  have hV : Measurable (fun q : Seed × History n => observationValue (q.2 j)) :=
    measurable_observationValue.comp ((measurable_pi_apply j).comp measurable_snd)
  have hH : Measurable (fun q : Seed × History n =>
      truncateHistory q.2 (observationTime (q.2 j))) := by
    apply measurable_pi_lambda
    intro i
    exact measurable_truncateObservation ((measurable_pi_apply i).comp measurable_snd) hT
  have hd : Measurable (fun q : Seed × History n => π.decide q.1 (observationTime (q.2 j)) j (observationValue (q.2 j)) (truncateHistory q.2 (observationTime (q.2 j)))) :=
    hπ.comp (measurable_fst.prodMk (hT.prodMk (measurable_const.prodMk (hV.prodMk hH))))
  exact ((measurableSet_observation_none.preimage ((measurable_pi_apply j).comp measurable_snd)).compl).inter
    (hd (measurableSet_singleton true))

lemma Policy.earlier_isMeasurable (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (hπ : π.IsMeasurable) (hρ : ρ.IsMeasurable) : (π.earlier ρ).IsMeasurable := by
  let Ω := (Seed × OtherSeed) × (ℝ × (Fin n × (ℝ × History n)))
  have hp : Measurable (fun q : Ω => π.decide q.1.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    hπ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hq : Measurable (fun q : Ω => ρ.decide q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    hρ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_of_countable (f := fun p : Bool × Bool => p.1 || p.2)).comp (hp.prodMk hq)

lemma Policy.later_isMeasurable (π : Policy Seed n) (ρ : Policy OtherSeed n)
    (hπ : π.IsMeasurable) (hρ : ρ.IsMeasurable) : (π.later ρ).IsMeasurable := by
  classical
  let Ω := (Seed × OtherSeed) × (ℝ × (Fin n × (ℝ × History n)))
  have hp : Measurable (fun q : Ω => π.decide q.1.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    hπ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hq : Measurable (fun q : Ω => ρ.decide q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    hρ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hH : Measurable (fun q : Ω => q.2.2.2.2) := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hpp : Measurable (fun q : Ω => Decidable.decide (π.acceptedInPast q.1.1 q.2.2.2.2)) := by
    apply measurable_to_bool
    simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq,Function.comp_def,Set.mem_setOf_eq] using
      ((π.measurableSet_acceptedInPast hπ).preimage ((measurable_fst.comp measurable_fst).prodMk hH))
  have hqp : Measurable (fun q : Ω => Decidable.decide (ρ.acceptedInPast q.1.2 q.2.2.2.2)) := by
    apply measurable_to_bool
    simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq,Function.comp_def,Set.mem_setOf_eq] using
      ((ρ.measurableSet_acceptedInPast hρ).preimage ((measurable_snd.comp measurable_fst).prodMk hH))
  exact (measurable_of_countable (f := fun p : Bool × Bool × Bool × Bool =>
    (p.1 && (p.2.1 || p.2.2.1)) || (p.2.1 && p.2.2.2))).comp
      (hp.prodMk (hq.prodMk (hqp.prodMk hpp)))
end Measurability

end ProphetSecretary.Model
