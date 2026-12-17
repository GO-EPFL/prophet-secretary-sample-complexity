import ProphetSecretary.Probability.FutureOfferRefresh
import ProphetSecretary.Model.CanonicalContinuationDuration
import ProphetSecretary.Probability.BlockIndependence
import ProphetSecretary.Model.ThresholdSelectionMonotonicity
import ProphetSecretary.Model.MappedBellmanLoss

/-!
# Fresh future after the candidate observation

The prefix includes the candidate at its fixed arrival time and every earlier
identity, including zero-valued observations. The remaining offers are sampled
independently with their original laws and relative uniform clocks.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def candidatePrefix (i : Fin n) (t : ℝ) (x u : Fin n → ℝ) : History n :=
  fun j => if j=i then some (t,x i) else if u j<t then some (u j,x j) else none

lemma candidatePrefix_valid (i : Fin n) (t : ℝ) (x u : Fin n → ℝ) :
    ValidPrefix (otherUnseen u i t) t (candidatePrefix i t x u) := by
  constructor
  · intro j hj
    obtain ⟨hji,hjt⟩ := Finset.mem_filter.mp hj
    have hjne : j≠i := Finset.mem_erase.mp hji |>.1
    simp only [candidatePrefix,if_neg hjne,if_neg (not_lt.mpr hjt)]
  · intro j hj
    by_cases hji : j=i
    · refine ⟨t,x i,?_,le_rfl⟩
      simp only [candidatePrefix,if_pos hji]
    · have hjt : u j<t := by
        by_contra hnot
        exact hj (by simp only [otherUnseen,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,
          and_true]; exact ⟨hji,le_of_not_gt hnot⟩)
      refine ⟨u j,x j,?_,hjt.le⟩
      simp only [candidatePrefix,if_neg hji,if_pos hjt]

noncomputable def offerPairsState (A : Finset (Fin n)) (z : Fin n → ℝ×ℝ) : World A.card Unit :=
  ((fun j => (z (stateEmbedding A j)).1),(fun j => (z (stateEmbedding A j)).2),())

lemma Instance.offerPairsState_measurePreserving (P : Instance n) (A : Finset (Fin n)) :
    MeasurePreserving (offerPairsState A) P.offerPairsLaw ((P.restrictTo A).worldLaw (Measure.dirac ())) := by
  have hU : MeasurePreserving (fun z : Fin n → ℝ×ℝ => (z,())) P.offerPairsLaw
      (P.offerPairsLaw.prod (Measure.dirac ())) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.prod_dirac]
  exact (P.freshWorld_measurePreserving (Measure.dirac ()) A).comp
    ((P.offerPairsWorld_measurePreserving (Measure.dirac ())).comp hU)

lemma refreshWorldOffers_candidate_values (i : Fin n) (t : ℝ) (x u : Fin n → ℝ)
    (z : Fin n → ℝ×ℝ) :
    (refreshWorldOffers i t ((x,u,()),z)).1=
      extendValues (otherUnseen u i t) (candidatePrefix i t x u) (offerPairsState (otherUnseen u i t) z).1 := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,ite_true,
      extendValues,otherUnseen,Finset.mem_filter,Finset.mem_erase,ne_eq,not_true_eq_false,false_and,
      dite_false,candidatePrefix,observationValue,Option.elim_some]
  · by_cases hjt : u j<t
    · have hjA : j∉otherUnseen u i t := by simp [otherUnseen,hji,not_le.mpr hjt]
      simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,
        refreshOffer,extendValues,dif_neg hjA,candidatePrefix,if_pos hjt,
        observationValue,Option.elim_some]
    · have hjA : j∈otherUnseen u i t := by simp [otherUnseen,hji,le_of_not_gt hjt]
      simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,
        refreshOffer,if_neg hjt,extendValues,dif_pos hjA,offerPairsState,stateEmbedding_stateIndex]

lemma refreshWorldOffers_candidate_clocks (i : Fin n) (t : ℝ) (x u : Fin n → ℝ)
    (z : Fin n → ℝ×ℝ) :
    Function.update (refreshWorldOffers i t ((x,u,()),z)).2.1 i t=
      extendClocks (otherUnseen u i t) t (candidatePrefix i t x u) (offerPairsState (otherUnseen u i t) z).2.1 := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [Function.update_self,extendClocks,otherUnseen,Finset.mem_filter,Finset.mem_erase,
      ne_eq,not_true_eq_false,false_and,dite_false,candidatePrefix,
      ite_true,observationTime,Option.elim_some]
  · rw [Function.update_of_ne hji]
    by_cases hjt : u j<t
    · have hjA : j∉otherUnseen u i t := by simp [otherUnseen,hji,not_le.mpr hjt]
      simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,
        refreshOffer,extendClocks,dif_neg hjA,candidatePrefix,if_pos hjt,
        observationTime,Option.elim_some]
    · have hjA : j∈otherUnseen u i t := by simp [otherUnseen,hji,le_of_not_gt hjt]
      simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,
        refreshOffer,if_neg hjt,extendClocks,dif_pos hjA,offerPairsState,stateEmbedding_stateIndex,
        Instance.tailClock]

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The conditional future floor is realized by refreshing the actual unseen
values and clocks after a rejected candidate observation. -/
theorem Instance.canonical_refreshed_candidate_duration_floor (P : Instance n)
    {cap w c t s : ℝ} (hcap0 : 0≤cap) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s) (ht0 : 0≤t) (hts : t≤1-s)
    (i : Fin n) (x u : Fin n → ℝ)
    (hReject : PrefixRejected (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule ()
      (otherUnseen u i t) (candidatePrefix i t x u)) :
    c*s^2/(2*(c+2*w*cap))≤
      ∫ z : Fin n → ℝ×ℝ,
        (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule.stoppingTime
          () Finset.univ (refreshWorldOffers i t ((x,u,()),z)).1
          (Function.update (refreshWorldOffers i t ((x,u,()),z)).2.1 i t)-t ∂P.offerPairsLaw := by
  let A := otherUnseen u i t
  let H := candidatePrefix i t x u
  let π := P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le
  let F : World A.card Unit → ℝ := fun ω => π.rule.stoppingTime () Finset.univ
    (extendValues A H ω.1) (extendClocks A t H ω.2.1)-t
  have hF : Measurable F := by
    apply Measurable.sub_const
    apply π.rule.measurable_stoppingTime π.measurable_rule measurable_const
    · intro j
      by_cases hj : j∈A
      · simp only [extendValues,dif_pos hj]
        exact (measurable_pi_apply (stateIndex A j hj)).comp measurable_fst
      · simp only [extendValues,dif_neg hj]
        exact measurable_const
    · intro j
      by_cases hj : j∈A
      · simp only [extendClocks,dif_pos hj]
        exact measurable_const.add (measurable_const.mul
          ((measurable_pi_apply (stateIndex A j hj)).comp (measurable_fst.comp measurable_snd)))
      · simp only [extendClocks,dif_neg hj]
        exact measurable_const
  have hEq : (∫ z : Fin n → ℝ×ℝ,F (offerPairsState A z) ∂P.offerPairsLaw)=
      ∫ ω : World A.card Unit,F ω ∂(P.restrictTo A).worldLaw (Measure.dirac ()) :=
    (P.offerPairsState_measurePreserving A).hasLaw.integral_comp hF.aestronglyMeasurable
  have hLower := P.canonical_continuation_duration_floor hcap0 hcap hw hc hs ht0 hts
    A H (candidatePrefix_valid i t x u) hReject
  rw [← hEq] at hLower
  convert hLower using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    dsimp only [F]
    rw [refreshWorldOffers_candidate_values,refreshWorldOffers_candidate_clocks]

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

lemma candidatePrefix_before (i : Fin n) (t : ℝ) (x u : Fin n → ℝ)
    (hui : u i=t) {v : ℝ} (hvt : v≤t) :
    prefixBefore (candidatePrefix i t x u) v=history Finset.univ x u v := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [candidatePrefix,ite_true,prefixBefore,observationTime,Option.elim_some,
      history,Finset.mem_univ,true_and,hui]
  · by_cases hjt : u j<t
    · simp only [candidatePrefix,if_neg hji,if_pos hjt,prefixBefore,observationTime,
        Option.elim_some,history,Finset.mem_univ,true_and]
    · have hjv : ¬u j<v := fun hj => hjt (hj.trans_le hvt)
      simp only [candidatePrefix,if_neg hji,if_neg hjt,prefixBefore,observationTime,
        Option.elim_none,history,Finset.mem_univ,true_and,if_neg hjv]
      split_ifs <;> rfl

/-- A reached rejection determines a fully rejected through-candidate prefix. -/
lemma Policy.candidatePrefix_rejected (π : Policy Seed n) (r : Seed)
    (i : Fin n) (x u : Fin n → ℝ) (hr : π.Reaches r x u i)
    (ha : π.action r Finset.univ x u i=false) :
    PrefixRejected π r (otherUnseen u i (u i)) (candidatePrefix i (u i) x u) := by
  intro j hj
  by_cases hji : j=i
  · subst j
    simpa only [candidatePrefix,ite_true,observationTime,observationValue,Option.elim_some,
      candidatePrefix_before i (u i) x u rfl le_rfl,Policy.action] using ha
  · have hjt : u j<u i := by
      by_contra hnot
      exact hj (by simp only [otherUnseen,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,
        and_true]; exact ⟨hji,le_of_not_gt hnot⟩)
    have hfalse : π.action r Finset.univ x u j=false := by
      cases he : π.action r Finset.univ x u j with
      | false => rfl
      | true =>
          have hacc : j∈π.accepted r Finset.univ x u :=
            (π.mem_accepted r Finset.univ x u j).mpr ⟨Finset.mem_univ j,he⟩
          exact (not_le_of_gt hjt (hr.trans (π.stoppingTime_le_of_accepted r Finset.univ x u j hacc))).elim
    simpa only [candidatePrefix,if_neg hji,if_pos hjt,observationTime,observationValue,Option.elim_some,
      candidatePrefix_before i (u i) x u rfl hjt.le,Policy.action] using hfalse

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

/-- In a candidate-selection disagreement, the rejecting execution has rejected
the complete prefix through that arrival. -/
theorem thresholdPolicy.candidate_disagreement_rejected_prefix
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (r : Seed) (x u : Fin n → ℝ) (i : Fin n) (a b : ℝ)
    (hu : Function.Injective u)
    (hSelect : (thresholdPolicy θ).ActualSelects r Finset.univ (Function.update x i b) u i)
    (hNo : ¬(thresholdPolicy θ).ActualSelects r Finset.univ (Function.update x i a) u i) :
    PrefixRejected (thresholdPolicy θ) r (otherUnseen u i (u i))
      (candidatePrefix i (u i) (Function.update x i a) u) := by
  let π := thresholdPolicy θ
  have hReach : π.Reaches r (Function.update x i a) u i := by
    apply (π.le_stoppingTime_iff r Finset.univ (Function.update x i a) u (u i)).mpr
    refine ⟨hSelect.1.2.trans_le (π.stoppingTime_le_one _ _ _ _),?_⟩
    intro j hj
    by_cases hji : j=i
    · exact hji ▸ le_rfl
    · obtain ⟨hjD,hAct⟩ := (π.mem_accepted r Finset.univ _ u j).mp hj
      have hAcc : j∈π.accepted r Finset.univ (Function.update x i b) u :=
        (π.mem_accepted r Finset.univ _ u j).mpr ⟨hjD,
          (thresholdPolicy.action_update_other θ r Finset.univ x u i j hji a b).symm.trans hAct⟩
      exact hSelect.1.2.trans_le (π.stoppingTime_le_of_accepted _ _ _ _ _ hAcc)
  have hAct : π.action r Finset.univ (Function.update x i a) u i=false := by
    cases he : π.action r Finset.univ (Function.update x i a) u i with
    | false => rfl
    | true => exact (hNo ((π.actualSelects_iff_reaches_and_action r _ u hu i).mpr ⟨hReach,he⟩)).elim
  exact π.candidatePrefix_rejected r i (Function.update x i a) u hReach hAct

end ProphetSecretary.Model
