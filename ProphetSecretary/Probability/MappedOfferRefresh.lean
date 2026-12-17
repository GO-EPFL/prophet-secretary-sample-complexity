import ProphetSecretary.Probability.FutureOfferRefresh
import ProphetSecretary.Model.ValueTransform

/-!
# Display transformations commute with fresh futures

The raw candidate values may be retained as auxiliary coordinates. Only fresh
future values are pushed forward; an inverse display map is unnecessary.
-/
open MeasureTheory
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*}

noncomputable def mapOfferPairs (f : Fin n → ℝ → ℝ) (z : Fin n → ℝ×ℝ) : Fin n → ℝ×ℝ :=
  fun j => (f j (z j).1,(z j).2)

lemma Instance.mapOfferPairs_measurePreserving (P : Instance n) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j,Measurable (f j)) (hn : ∀ j,∀ᵐ x ∂P.law j,0≤f j x) :
    MeasurePreserving (mapOfferPairs f) P.offerPairsLaw (P.mapValues f hf hn).offerPairsLaw := by
  exact measurePreserving_pi _ _ (fun j =>
    (show MeasurePreserving (f j) (P.law j) ((P.law j).map (f j)) from ⟨hf j,rfl⟩).prod
      (MeasurePreserving.id Instance.uniformClock))

lemma refreshWorldOffers_mapValues (f : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ)
    (ω : World n Seed) (z : Fin n → ℝ×ℝ) :
    transformWorld f (refreshWorldOffers i t (ω,z))=
      refreshWorldOffers i t (transformWorld f ω,mapOfferPairs f z) := by
  apply Prod.ext
  · funext j
    by_cases hji : j=i
    · simp only [transformWorld,refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,
        if_pos hji,mapOfferPairs]
    · simp only [transformWorld,refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,
        if_neg hji,refreshOffer,mapOfferPairs]
      split_ifs <;> rfl
  · apply Prod.ext
    · funext j
      by_cases hji : j=i
      · simp only [transformWorld,refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,
          if_pos hji,mapOfferPairs]
      · simp only [transformWorld,refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,
          if_neg hji,refreshOffer,mapOfferPairs]
        split_ifs <;> rfl
    · rfl

lemma Policy.display_candidate_refreshed_duration (π : Policy Seed n)
    (f : Fin n → ℝ → ℝ) (r : Seed) (i : Fin n) (t : ℝ)
    (x u : Fin n → ℝ) (z : Fin n → ℝ×ℝ) :
    (π.pullbackValuesBy id (fun _ => f)).stoppingTime r Finset.univ
      (refreshWorldOffers i t ((x,u,()),z)).1
      (Function.update (refreshWorldOffers i t ((x,u,()),z)).2.1 i t)=
    π.stoppingTime r Finset.univ
      (refreshWorldOffers i t (((fun j => f j (x j)),u,()),mapOfferPairs f z)).1
      (Function.update (refreshWorldOffers i t (((fun j => f j (x j)),u,()),mapOfferPairs f z)).2.1 i t) := by
  rw [π.pullbackValuesBy_stoppingTime]
  have he := refreshWorldOffers_mapValues f i t (x,u,()) z
  have hx := congrArg Prod.fst he
  have hu := congrArg (fun ω : World n Unit => ω.2.1) he
  change (fun j => f j ((refreshWorldOffers i t ((x,u,()),z)).1 j))=_ at hx
  change (refreshWorldOffers i t ((x,u,()),z)).2.1=
    (refreshWorldOffers i t (((fun j => f j (x j)),u,()),mapOfferPairs f z)).2.1 at hu
  rw [hx,hu]
  rfl

end ProphetSecretary.Model
