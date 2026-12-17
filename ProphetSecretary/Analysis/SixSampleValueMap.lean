import ProphetSecretary.Analysis.SixSampleSeedMap

/-! # Ordered-field and state interpretation of six-sample estimates -/

open scoped BigOperators

namespace ProphetSecretary.Analysis

lemma sixSampleTreeMap_id {Seed : Type*} (r : ℕ) (t : SixSampleTree Seed r) :
    sixSampleTreeMap id r t=t := by
  induction t with
  | zero => rfl
  | one s => rfl
  | step p s u l hp hu hl => simp only [sixSampleTreeMap,hp,hu,hl,id_eq]

variable {K L : Type*} [Field K] [Field L]

/-- The transport records every field read by the evaluator. The state
invariant is preserved at each sampled child. -/
theorem sixSampleEstimate_valueMap {State State' Seed Seed' Out Out' : Type*}
    (f : K →+* L) (D : MultilevelRecursion State Seed Out K) (E : MultilevelRecursion State' Seed' Out' L)
    (view : State → State') (seed : Seed → Seed') (Valid : State → Prop)
    (hFlag : ∀ x,Valid x → D.isEmpty x=E.isEmpty (view x))
    (hEmpty : ∀ x,Valid x → f (D.emptyValue x)=E.emptyValue (view x))
    (hOffset : ∀ x,Valid x → f (D.offset x)=E.offset (view x))
    (hChild : ∀ x,Valid x → ∀ s,view (D.child x (D.sample x s))=E.child (view x) (E.sample (view x) (seed s)))
    (hValid : ∀ x,Valid x → ∀ s,Valid (D.child x (D.sample x s)))
    (hPayoff : ∀ x,Valid x → ∀ s a,f (D.payoff x (D.sample x s) a)=E.payoff (view x) (E.sample (view x) (seed s)) (f a))
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) (hx : Valid x) :
    f (sixSampleEstimate D r x t)=sixSampleEstimate E r (view x) (sixSampleTreeMap seed r t) := by
  have hWait (x : State) (hx : Valid x) :
      f (if D.isEmpty x then D.emptyValue x else D.offset x)=
      (if E.isEmpty (view x) then E.emptyValue (view x) else E.offset (view x)) := by
    rw [hFlag x hx]
    split_ifs <;> first | exact hEmpty x hx | exact hOffset x hx
  induction t generalizing x with
  | zero => exact hWait x hx
  | one s =>
    by_cases he : D.isEmpty x=true
    · have he' : E.isEmpty (view x)=true := (hFlag x hx).symm.trans he
      simpa only [sixSampleEstimate,sixSampleTreeMap,he,he',if_true] using hEmpty x hx
    · have he' : ¬E.isEmpty (view x)=true := fun h => he ((hFlag x hx).trans h)
      simp only [sixSampleEstimate,sixSampleTreeMap,if_neg he,if_neg he',map_add,map_mul,map_div₀,
        map_one,map_ofNat,map_sum,hOffset x hx,hPayoff x hx]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      rw [hWait _ (hValid x hx (s j)),hChild x hx (s j)]
  | step p s u l hp hu hl =>
    by_cases he : D.isEmpty x=true
    · have he' : E.isEmpty (view x)=true := (hFlag x hx).symm.trans he
      simpa only [sixSampleEstimate,sixSampleTreeMap,he,he',if_true] using hEmpty x hx
    · have he' : ¬E.isEmpty (view x)=true := fun h => he ((hFlag x hx).trans h)
      simp only [sixSampleEstimate,sixSampleTreeMap,if_neg he,if_neg he',map_add,map_mul,map_div₀,
        map_one,map_ofNat,map_sum,map_sub,hPayoff x hx,hp _ x hx,
        hu _ _ (hValid x hx _),hl _ _ (hValid x hx _),hChild x hx]

end ProphetSecretary.Analysis
