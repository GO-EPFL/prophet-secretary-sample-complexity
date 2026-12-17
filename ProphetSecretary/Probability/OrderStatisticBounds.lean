import ProphetSecretary.Probability.FiniteOrderStatistic

/-!
# Order statistics under monotone maps and interval bounds

The subset representation retains repeated observations. Monotone maps
commute with the statistic, so an ordered collection of category
intervals also bounds the corresponding statistic of points in them.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Probability
variable {ι α β : Type*} [Fintype ι] [LinearOrder α] [LinearOrder β]

lemma sampleOrderStatistic_mono (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (x y : ι → α) (hxy : ∀ i,x i≤y i) :
    sampleOrderStatistic r hr0 hrN x≤sampleOrderStatistic r hr0 hrN y := by
  apply (le_sampleOrderStatistic_iff r hr0 hrN y _).mpr
  have hCount := (le_sampleOrderStatistic_iff r hr0 hrN x _).mp (le_refl (sampleOrderStatistic r hr0 hrN x))
  apply hCount.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,hi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans (hxy i)⟩

lemma sampleOrderStatistic_map (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (x : ι → α) (f : α → β) (hf : Monotone f) :
    f (sampleOrderStatistic r hr0 hrN x)=sampleOrderStatistic r hr0 hrN (f ∘ x) := by
  unfold sampleOrderStatistic
  rw [Finset.apply_sup'_eq_sup'_comp _ f (fun a b => hf.map_sup a b)]
  apply Finset.sup'_congr _ rfl
  intro A _
  exact Finset.apply_inf'_eq_inf'_comp (orderSubset_nonempty hr0 A.property) f (fun a b => hf.map_inf a b)

lemma sampleOrderStatistic_attained (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (x : ι → α) : ∃ i,sampleOrderStatistic r hr0 hrN x=x i := by
  obtain ⟨A,_hA,heA⟩ := Finset.exists_mem_eq_sup'
    (Finset.attach_nonempty_iff.mpr (orderSubsets_nonempty hrN))
    (fun A : {A : Finset ι // A∈orderSubsets ι r} => A.val.inf' (orderSubset_nonempty hr0 A.property) x)
  obtain ⟨i,_hi,heI⟩ := Finset.exists_mem_eq_inf' (orderSubset_nonempty hr0 A.property) x
  exact ⟨i,heA.trans heI⟩

/-- Sorting within-category points selects a point in the interval of
the selected category, even when categories or endpoint values repeat. -/
theorem sampleOrderStatistic_interval (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (c : ι → α) (x : ι → β) (lo hi : α → β) (hlo : Monotone lo) (hhi : Monotone hi)
    (hx : ∀ i,x i∈Icc (lo (c i)) (hi (c i))) :
    sampleOrderStatistic r hr0 hrN x∈Icc
      (lo (sampleOrderStatistic r hr0 hrN c)) (hi (sampleOrderStatistic r hr0 hrN c)) := by
  have hL := sampleOrderStatistic_mono r hr0 hrN (lo ∘ c) x (fun i => (hx i).1)
  have hU := sampleOrderStatistic_mono r hr0 hrN x (hi ∘ c) (fun i => (hx i).2)
  rw [← sampleOrderStatistic_map r hr0 hrN c lo hlo] at hL
  rw [← sampleOrderStatistic_map r hr0 hrN c hi hhi] at hU
  exact ⟨hL,hU⟩

end ProphetSecretary.Probability
