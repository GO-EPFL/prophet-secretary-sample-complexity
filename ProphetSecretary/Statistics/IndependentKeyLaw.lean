import ProphetSecretary.Statistics.IndependentKeyBranch

/-! # The complete independent-key sampler law -/

open MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model

variable {n : ℕ}

lemma independentKeyTransition_decompose {R : Type*} [AddCommMonoid R]
    (A : Finset (Fin n)) (p coin key : Fin n → ℝ)
    (f : Option (Fin n) × ℝ × Finset (Fin n) → R) :
    f (independentKeyTransition A p coin key)=
      (if (independentKeyTransition A p coin key).1=none then f (none,0,∅) else 0)+
      ∑ i∈A, ∑ B∈(A.erase i).powerset,
        if (independentKeyTransition A p coin key).1=some i ∧
          (independentKeyTransition A p coin key).2.2=B then f (some i,key i,B) else 0 := by
  let D := A.filter (fun j => coin j≤4*p j/(1+4*p j))
  cases hw : keyWinnerList key (D.sort (·≤·)) with
  | none => simp [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,hw]
  | some i =>
    have hOut : independentKeyTransition A p coin key=
        (some i,key i,A.filter (fun j => j≠i ∧ key j<key i)) := by
      simp only [independentKeyTransition,show A.filter (fun j => coin j≤4*p j/(1+4*p j))=D from rfl,hw]
    have hs := independentKeyTransition_support A p coin key i (by rw [hOut])
    rw [hOut] at hs ⊢
    simp only [Option.some_ne_none,if_false,Option.some.injEq,zero_add]
    rw [Finset.sum_eq_single i]
    · simp only [ite_and,ite_true]
      rw [Finset.sum_eq_single (A.filter (fun j => j≠i ∧ key j<key i))]
      · simp
      · intro B _ hB
        simp only [if_neg (Ne.symm hB)]
      · intro hB
        exact False.elim (hB (Finset.mem_powerset.mpr hs.2))
    · intro j _ hji
      simp [Ne.symm hji]
    · exact fun h => False.elim (h hs.1)

lemma lintegral_independentKeyTransition (A : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j)
    (f : Option (Fin n) × ℝ × Finset (Fin n) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (independentKeyTransition A p x.1 x.2)
      ∂(Instance.clocksLaw n).prod (Instance.clocksLaw n))=
      ENNReal.ofReal (1/plannerWeight A p)*f (none,0,∅)+
      ∑ i∈A, ∑ B∈(A.erase i).powerset,
        ∫⁻ s, ENNReal.ofReal ((4*p i*plannerWeight B p/plannerWeight A p)*
          s^B.card*(1-s)^((A.erase i).card-B.card))*f (some i,s,B) ∂Instance.uniformClock := by
  let μ := (Instance.clocksLaw n).prod (Instance.clocksLaw n)
  let F : Fin n → Finset (Fin n) → ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ≥0∞ := fun i B x =>
    if (independentKeyTransition A p x.1 x.2).1=some i ∧
      (independentKeyTransition A p x.1 x.2).2.2=B then f (some i,x.2 i,B) else 0
  have hF (i : Fin n) (B : Finset (Fin n)) : Measurable (F i B) :=
    Measurable.ite (measurableSet_independentKeyBranch A p i B)
      (hf.comp (measurable_const.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const)))
      measurable_const
  let N : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ≥0∞ := fun x =>
    if (independentKeyTransition A p x.1 x.2).1=none then f (none,0,∅) else 0
  have hNset : MeasurableSet {x : (Fin n → ℝ) × (Fin n → ℝ) |
      (independentKeyTransition A p x.1 x.2).1=none} :=
    measurableSet_eq_fun (measurable_independentKeyTransition A p).fst measurable_const
  have hN : Measurable N := Measurable.ite hNset measurable_const measurable_const
  have hpoint : (fun x => f (independentKeyTransition A p x.1 x.2))=
      fun x => N x+∑ i∈A,∑ B∈(A.erase i).powerset,F i B x := by
    funext x
    exact independentKeyTransition_decompose A p x.1 x.2 f
  rw [hpoint,lintegral_add_left hN]
  congr 1
  · have hNI : N={x : (Fin n → ℝ) × (Fin n → ℝ) |
        (independentKeyTransition A p x.1 x.2).1=none}.indicator (fun _ => f (none,0,∅)) := by
      funext x
      by_cases h : (independentKeyTransition A p x.1 x.2).1=none <;> simp [N,h]
    rw [hNI,lintegral_indicator_const hNset]
    have hh := congrArg ENNReal.ofReal (independentKeyTransition_null_probability A p hp)
    rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    rw [hh,mul_comm]
  · rw [lintegral_finsetSum A (fun i _ => Finset.measurable_sum _ (fun B _ => hF i B))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_finsetSum _ (fun B _ => hF i B)]
    apply Finset.sum_congr rfl
    intro B hB
    exact lintegral_independentKeyBranch A B p hp i hi (Finset.mem_powerset.mp hB)
      (fun s => f (some i,s,B)) (hf.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))

end ProphetSecretary.Statistics
