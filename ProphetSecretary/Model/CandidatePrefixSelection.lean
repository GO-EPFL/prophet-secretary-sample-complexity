import ProphetSecretary.Model.CandidatePrefixRefresh

/-!
# Candidate selection depends only on its observed prefix

Independent completions of a through-candidate prefix preserve the candidate's
selection event. No values or clocks in the remaining future enter the event.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

lemma candidatePrefix_other_time_lt (i : Fin n) (t : ℝ) (x u : Fin n → ℝ)
    {j : Fin n} (hj : j∉otherUnseen u i t) (hji : j≠i) :
    observationTime (candidatePrefix i t x u j)<t := by
  have hlt : u j<t := by
    by_contra hnot
    exact hj (by simp only [otherUnseen,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,
      and_true]; exact ⟨hji,le_of_not_gt hnot⟩)
  simpa only [candidatePrefix,if_neg hji,if_pos hlt,observationTime,Option.elim_some] using hlt

/-- Exact prefix characterization, valid for every causal policy and every
strictly later completion. -/
theorem Policy.actualSelects_candidatePrefix_extension_iff (π : Policy Seed n) (r : Seed)
    (i : Fin n) {t : ℝ} (ht : t<1) (x u : Fin n → ℝ)
    (y v : Fin (otherUnseen u i t).card → ℝ) (hv : ∀ j,0<v j) :
    let A := otherUnseen u i t
    let H := candidatePrefix i t x u
    π.ActualSelects r Finset.univ (extendValues A H y) (extendClocks A t H v) i ↔
      π.decide r t i (x i) (prefixBefore H t)=true ∧
      ∀ j∉A,j≠i → π.decide r (observationTime (H j)) j (observationValue (H j))
        (prefixBefore H (observationTime (H j)))=false := by
  let A := otherUnseen u i t
  let H := candidatePrefix i t x u
  let X := extendValues A H y
  let U := extendClocks A t H v
  have hH : ValidPrefix A t H := candidatePrefix_valid i t x u
  have hiA : i∉A := by simp only [A,otherUnseen,Finset.mem_filter,Finset.mem_erase,ne_eq,not_true_eq_false,false_and,not_false_eq_true]
  have hUi : U i=t := by simp only [U,extendClocks,dif_neg hiA,H,candidatePrefix,ite_true,observationTime,Option.elim_some]
  have hActi : π.action r Finset.univ X U i=π.decide r t i (x i) (prefixBefore H t) := by
    rw [π.action_extend_observed A ht H hH r y v hv i hiA]
    simp only [H,candidatePrefix,ite_true,observationTime,observationValue,Option.elim_some]
  have hUfuture (j : Fin n) (hj : j∈A) : t<U j := by
    change t<(if h : j∈A then t+(1-t)*v (stateIndex A j h) else observationTime (H j))
    rw [dif_pos hj]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht) (hv _))
  have hUold (j : Fin n) (hj : j∉A) (hji : j≠i) : U j<t := by
    change (if h : j∈A then t+(1-t)*v (stateIndex A j h) else observationTime (H j))<t
    rw [dif_neg hj]
    exact candidatePrefix_other_time_lt i t x u hj hji
  constructor
  · intro hSel
    refine ⟨?_,?_⟩
    · have h := (π.mem_accepted r Finset.univ X U i).mp hSel.1.1 |>.2
      rwa [hActi] at h
    · intro j hj hji
      have hNo : π.action r Finset.univ X U j=false := by
        cases he : π.action r Finset.univ X U j with
        | false => rfl
        | true =>
          have hAcc : j∈π.accepted r Finset.univ X U :=
            (π.mem_accepted r Finset.univ X U j).mpr ⟨Finset.mem_univ j,he⟩
          have hle := hSel.1.2.trans_le (π.stoppingTime_le_of_accepted r Finset.univ X U j hAcc)
          change U i≤U j at hle
          rw [hUi] at hle
          exact (not_le_of_gt (hUold j hj hji) hle).elim
      rwa [π.action_extend_observed A ht H hH r y v hv j hj] at hNo
  · rintro ⟨hAct,hPast⟩
    have hAcc : i∈π.accepted r Finset.univ X U :=
      (π.mem_accepted r Finset.univ X U i).mpr ⟨Finset.mem_univ i,hActi.trans hAct⟩
    have htime : U i=π.stoppingTime r Finset.univ X U := by
      apply le_antisymm _ (π.stoppingTime_le_of_accepted _ _ _ _ _ hAcc)
      apply (π.le_stoppingTime_iff r Finset.univ X U (U i)).mpr
      refine ⟨hUi.trans_le ht.le,?_⟩
      intro j hj
      by_cases hjA : j∈A
      · exact hUi.trans_le (hUfuture j hjA).le
      · by_cases hji : j=i
        · exact hji ▸ le_rfl
        · have ha := (π.mem_accepted r Finset.univ X U j).mp hj |>.2
          rw [π.action_extend_observed A ht H hH r y v hv j hjA,hPast j hjA hji] at ha
          contradiction
    refine ⟨⟨hAcc,htime⟩,?_⟩
    intro j hj
    have hEq : U j=t := hj.2.trans (htime.symm.trans hUi)
    by_cases hji : j=i
    · exact hji ▸ le_rfl
    · by_cases hjA : j∈A
      · exact (ne_of_gt (hUfuture j hjA) hEq).elim
      · exact (ne_of_lt (hUold j hjA hji) hEq).elim

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

lemma candidatePrefix_extend_original_values (i : Fin n) (t : ℝ) (x u : Fin n → ℝ) :
    extendValues (otherUnseen u i t) (candidatePrefix i t x u)
      (fun j => x (stateEmbedding (otherUnseen u i t) j))=x := by
  funext j
  by_cases hj : j∈otherUnseen u i t
  · simp only [extendValues,dif_pos hj,stateEmbedding_stateIndex]
  · by_cases hji : j=i
    · subst j
      simp only [extendValues,dif_neg hj,candidatePrefix,ite_true,observationValue,Option.elim_some]
    · have hlt : u j<t := by
        by_contra hnot
        exact hj (by simp only [otherUnseen,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,
          and_true]; exact ⟨hji,le_of_not_gt hnot⟩)
      simp only [extendValues,dif_neg hj,candidatePrefix,if_neg hji,if_pos hlt,observationValue,Option.elim_some]

lemma candidatePrefix_extend_original_clocks (i : Fin n) {t : ℝ} (ht : t<1) (x u : Fin n → ℝ) :
    extendClocks (otherUnseen u i t) t (candidatePrefix i t x u)
      (fun j => (u (stateEmbedding (otherUnseen u i t) j)-t)/(1-t))=Function.update u i t := by
  funext j
  by_cases hj : j∈otherUnseen u i t
  · have hji : j≠i := Finset.mem_erase.mp (Finset.mem_filter.mp hj).1 |>.1
    simp only [extendClocks,dif_pos hj,stateEmbedding_stateIndex,Function.update_of_ne hji]
    field_simp [(sub_pos.mpr ht).ne']
    ring
  · by_cases hji : j=i
    · subst j
      simp only [extendClocks,dif_neg hj,candidatePrefix,ite_true,observationTime,Option.elim_some,Function.update_self]
    · have hlt : u j<t := by
        by_contra hnot
        exact hj (by simp only [otherUnseen,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,
          and_true]; exact ⟨hji,le_of_not_gt hnot⟩)
      simp only [extendClocks,dif_neg hj,candidatePrefix,if_neg hji,if_pos hlt,observationTime,
        Option.elim_some,Function.update_of_ne hji]

/-- Refreshing future offers preserves the candidate selection event exactly. -/
theorem Policy.actualSelects_candidate_refresh_iff (π : Policy Seed n) (r : Seed)
    (i : Fin n) {t : ℝ} (ht : t<1) (x u : Fin n → ℝ)
    (hNoTie : ∀ j,j≠i → u j≠t) (z : Fin n → ℝ×ℝ) (hz : ∀ j,0<(z j).2) :
    π.ActualSelects r Finset.univ (refreshWorldOffers i t ((x,u,()),z)).1
      (Function.update (refreshWorldOffers i t ((x,u,()),z)).2.1 i t) i ↔
      π.ActualSelects r Finset.univ x (Function.update u i t) i := by
  let A := otherUnseen u i t
  have hv : ∀ j : Fin A.card,0<(u (stateEmbedding A j)-t)/(1-t) := by
    intro j
    have hj := stateEmbedding_mem A j
    have hge := (Finset.mem_filter.mp hj).2
    have hji := Finset.mem_erase.mp (Finset.mem_filter.mp hj).1 |>.1
    exact div_pos (sub_pos.mpr (lt_of_le_of_ne hge (hNoTie _ hji).symm)) (sub_pos.mpr ht)
  rw [refreshWorldOffers_candidate_values,refreshWorldOffers_candidate_clocks]
  have hFresh := π.actualSelects_candidatePrefix_extension_iff r i ht x u
    (offerPairsState A z).1 (offerPairsState A z).2.1 (fun j => hz (stateEmbedding A j))
  dsimp only at hFresh
  rw [hFresh]
  have he := π.actualSelects_candidatePrefix_extension_iff r i ht x u
    (fun j => x (stateEmbedding A j)) (fun j => (u (stateEmbedding A j)-t)/(1-t)) hv
  dsimp only at he
  rw [candidatePrefix_extend_original_values,candidatePrefix_extend_original_clocks i ht x u] at he
  exact he.symm

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.offerPairs_clocks_positive (P : Instance n) :
    ∀ᵐ z : Fin n → ℝ×ℝ ∂P.offerPairsLaw,∀ j,0<(z j).2 := by
  have hU : MeasurePreserving (fun z : Fin n → ℝ×ℝ => (z,())) P.offerPairsLaw
      (P.offerPairsLaw.prod (Measure.dirac ())) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.prod_dirac]
  exact ((P.offerPairsWorld_measurePreserving (Measure.dirac ())).comp hU).quasiMeasurePreserving.ae
    (P.world_clocks_positive (Measure.dirac ()))

lemma refreshWorldOffers_clocks_nonnegative (i : Fin n) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    (x u : Fin n → ℝ) (hu : ∀ j,0≤u j) (z : Fin n → ℝ×ℝ) (hz : ∀ j,0≤(z j).2) :
    ∀ j,0≤(Function.update (refreshWorldOffers i t ((x,u,()),z)).2.1 i t) j := by
  intro j
  by_cases hji : j=i
  · simpa only [hji,Function.update_self] using ht0
  · rw [Function.update_of_ne hji]
    simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,refreshOffer]
    by_cases hjt : u j<t
    · simpa only [if_pos hjt] using hu j
    · simp only [if_neg hjt,Instance.tailClock]
      exact add_nonneg ht0 (mul_nonneg (sub_nonneg.mpr ht1) (hz j))

end ProphetSecretary.Model
