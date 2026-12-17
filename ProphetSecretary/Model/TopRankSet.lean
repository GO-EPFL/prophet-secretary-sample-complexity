import ProphetSecretary.Model.TopRankQuantile
import ProphetSecretary.Analysis.BernoulliVoidComparison

/-!
# Upper rank sets and the probability of missing them

The analytic cut level and its finite atom prefix determine a measurable
upper segment. Independence bounds the probability of no eligible offer
by the exponential of the negative expected eligible count.
-/

open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.noEligible_probability (P : Instance n) (E : Fin n → Set ℝ)
    (hE : ∀ i, MeasurableSet (E i)) :
    P.valuesLaw.real {x | ∀ i,x i∉E i}=∏ i,(1-(P.law i).real (E i)) := by
  have he : {x : Fin n → ℝ | ∀ i,x i∉E i}=Set.univ.pi (fun i => (E i)ᶜ) := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_imp_iff,Set.mem_compl_iff]
  rw [he,Measure.real,Instance.valuesLaw,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (P.law i).real (E i)ᶜ=1-(P.law i).real (E i)
  simpa only [probReal_univ] using (measureReal_compl (μ := P.law i) (hE i))

lemma Instance.noEligible_probability_le_exp (P : Instance n) (E : Fin n → Set ℝ)
    (hE : ∀ i, MeasurableSet (E i)) :
    P.valuesLaw.real {x | ∀ i,x i∉E i}≤Real.exp (-(∑ i,(P.law i).real (E i))) := by
  rw [P.noEligible_probability E hE]
  have h := (ProphetSecretary.Analysis.bernoulli_void_comparison
    (fun i => (P.law i).real (E i)) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)).1
  exact sub_nonneg.mp h

lemma Instance.closedTailCount_eq_tail_add_atoms (P : Instance n) (a : ℝ) :
    (∑ i,(P.law i).real (Ici a))=P.tailCount a+∑ i,(P.law i).real {a} := by
  have he : Ici a=Ioi a∪{a} := by
    ext x
    simp only [Set.mem_Ici,Set.mem_union,Set.mem_Ioi,Set.mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm)
  rw [he]
  unfold Instance.tailCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact measureReal_union (μ := P.law i) (by simp : Disjoint (Ioi a) {a}) (measurableSet_singleton a)

/-- Paper label `lem:top-rank-set`. The returned level and atom prefix
preserve the prescribed order of identities at ties. -/
theorem Instance.exists_topRankSet (P : Instance n) {d B : ℝ} (hB : 0<B) :
    ∃ (a : ℝ) (j : ℕ), d≤a ∧ j≤n ∧
      (∀ i : Fin n, upperRankSegment a j i⊆Ioi d) ∧
      (∑ i,(P.law i).real (upperRankSegment a j i))≤B+1 ∧
      (B<P.tailCount d → B≤∑ i,(P.law i).real (upperRankSegment a j i)) ∧
      P.valuesLaw.real {x | d<Instance.maximum x ∧ ∃ i,ProphetWins x i ∧ x i∉upperRankSegment a j i}≤Real.exp (-B) := by
  by_cases hCount : B<P.tailCount d
  · obtain ⟨a,hda,hOpen,hClosed⟩ := P.exists_topRank_cut_level hB hCount
    rw [P.closedTailCount_eq_tail_add_atoms] at hClosed
    obtain ⟨j,hjn,hLo,hHi⟩ := P.exists_upperRankSegment_at_level hOpen hClosed
    refine ⟨a,j,hda.le,hjn,?_,hHi,fun _ => hLo,?_⟩
    · intro i x hx
      exact hda.trans_le (by rcases hx with hx | ⟨rfl,_⟩; exact hx.le; exact le_rfl)
    · have he : {x : Fin n → ℝ | d<Instance.maximum x ∧ ∃ i,ProphetWins x i ∧ x i∉upperRankSegment a j i}⊆
          {x | ∀ i,x i∉upperRankSegment a j i} := by
        rintro x ⟨_,i,hi,hni⟩ k hk
        exact hni (upperRankSegment_winner a j x i k hi hk)
      calc
        _ ≤ P.valuesLaw.real {x | ∀ i,x i∉upperRankSegment a j i} := measureReal_mono he
        _ ≤ Real.exp (-(∑ i,(P.law i).real (upperRankSegment a j i))) :=
          P.noEligible_probability_le_exp _ (measurableSet_upperRankSegment a j)
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hLo)
  · have hn := not_lt.mp hCount
    refine ⟨d,0,le_rfl,Nat.zero_le _,?_,?_,fun h => (hCount h).elim,?_⟩
    · intro i x hx
      rcases hx with hx | ⟨_,hj⟩
      · exact hx
      · omega
    · have he (i : Fin n) : upperRankSegment d 0 i=Ioi d := by
        ext x
        simp only [upperRankSegment,Set.mem_setOf_eq,Nat.not_lt_zero,and_false,or_false,Set.mem_Ioi]
      simp_rw [he]
      exact hn.trans (by linarith only [hB])
    · have he : {x : Fin n → ℝ | d<Instance.maximum x ∧ ∃ i,ProphetWins x i ∧ x i∉upperRankSegment d 0 i}=∅ := by
        ext x
        simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_and,not_exists]
        intro hmax i hi
        exact fun hni => hni (Or.inl (hi.2.1 ▸ hmax))
      rw [he,measureReal_empty]
      exact (Real.exp_pos _).le

end ProphetSecretary.Model
