import ProphetSecretary.Probability.FutureOfferRefresh
import ProphetSecretary.Probability.CandidateValue
import Mathlib.Probability.HasLaw

/-!
# Integrating candidate clocks and fresh futures

The second candidate value is an independent analytical coordinate. It is
kept fixed during future refresh. Random candidate arrival times are handled
by clock replacement and Fubini after the deterministic-time comparison.
-/
open MeasureTheory
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

noncomputable def refreshCandidateValuePair (i : Fin n) (t : ℝ)
    (z : (World n Seed×ℝ)×(Fin n → ℝ×ℝ)) : World n Seed×ℝ :=
  (refreshWorldOffers i t (z.1.1,z.2),z.1.2)

lemma Instance.refreshCandidateValuePair_measurePreserving (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) {t : ℝ} (ht0 : 0≤t) (ht1 : t<1) :
    MeasurePreserving (refreshCandidateValuePair i t)
      (((P.worldLaw ν).prod (P.law i)).prod P.offerPairsLaw)
      ((P.worldLaw ν).prod (P.law i)) :=
  ((P.refreshWorldOffers_measurePreserving ν i ht0 ht1).prod (MeasurePreserving.id (P.law i))).comp
    (measurePreserving_swap_last (P.worldLaw ν) (P.law i) P.offerPairsLaw)

noncomputable def forceCandidateClock (i : Fin n) (t : ℝ) (z : World n Seed×ℝ) : World n Seed×ℝ :=
  (Instance.replaceClock i (z.1,t),z.2)

lemma Instance.forceCandidateClock_measurePreserving (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) :
    MeasurePreserving (fun z : (World n Seed×ℝ)×ℝ => forceCandidateClock i z.2 z.1)
      (((P.worldLaw ν).prod (P.law i)).prod Instance.uniformClock)
      ((P.worldLaw ν).prod (P.law i)) :=
  ((P.replaceClock_measurePreserving ν i).prod (MeasurePreserving.id (P.law i))).comp
    (measurePreserving_swap_last (P.worldLaw ν) (P.law i) Instance.uniformClock)

/-- Condition on the candidate's independent uniform clock before applying any
comparison whose law-preservation proof was made at deterministic time. -/
theorem Instance.integral_eq_candidate_clock_integral (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) (F : World n Seed×ℝ → ℝ)
    (hF : Measurable F) (hI : Integrable F ((P.worldLaw ν).prod (P.law i))) :
    (∫ z,F z ∂(P.worldLaw ν).prod (P.law i))=
      ∫ t,(∫ z,F (forceCandidateClock i t z) ∂(P.worldLaw ν).prod (P.law i)) ∂Instance.uniformClock := by
  have hp := P.forceCandidateClock_measurePreserving ν i
  have he : (∫ z : (World n Seed×ℝ)×ℝ,F (forceCandidateClock i z.2 z.1)
      ∂((P.worldLaw ν).prod (P.law i)).prod Instance.uniformClock)=
      ∫ z,F z ∂(P.worldLaw ν).prod (P.law i) := hp.hasLaw.integral_comp hF.aestronglyMeasurable
  rw [← he]
  exact integral_prod_symm _ (hp.integrable_comp_of_integrable hI)

omit [MeasurableSpace Seed] in
lemma refreshWorldOffers_update_candidate_value (i : Fin n) (t a : ℝ)
    (ω : World n Seed) (z : Fin n → ℝ×ℝ) :
    refreshWorldOffers i t ((Function.update ω.1 i a,ω.2),z)=
      (Function.update (refreshWorldOffers i t (ω,z)).1 i a,(refreshWorldOffers i t (ω,z)).2) := by
  apply Prod.ext
  · funext j
    by_cases hji : j=i
    · subst j
      simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,ite_true,Function.update_self]
    · simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,
        refreshOffer,Function.update_of_ne hji]
  · apply Prod.ext
    · funext j
      by_cases hji : j=i
      · simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_pos hji]
      · simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,refreshOffer]
        split_ifs <;> rfl
    · rfl

omit [MeasurableSpace Seed] in
lemma refreshWorldOffers_update_candidate_clock (i : Fin n) (t a : ℝ)
    (ω : World n Seed) (z : Fin n → ℝ×ℝ) :
    refreshWorldOffers i t ((ω.1,(Function.update ω.2.1 i a,ω.2.2)),z)=
      ((refreshWorldOffers i t (ω,z)).1,(Function.update (refreshWorldOffers i t (ω,z)).2.1 i a,ω.2.2)) := by
  apply Prod.ext
  · funext j
    by_cases hji : j=i
    · subst j
      simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,ite_true]
    · simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,
        refreshOffer,Function.update_of_ne hji]
  · apply Prod.ext
    · funext j
      by_cases hji : j=i
      · subst j
        simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,ite_true,Function.update_self]
      · simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,if_neg hji,
          refreshOffer,Function.update_of_ne hji]
    · rfl

end ProphetSecretary.Model
