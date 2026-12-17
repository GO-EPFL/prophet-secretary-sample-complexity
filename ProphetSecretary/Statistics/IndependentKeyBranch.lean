import ProphetSecretary.Statistics.IndependentKeyReplacement

/-! # The actual non-null transition density -/

open MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model

variable {n : ℕ}

lemma measurableSet_independentKeyBranch (A : Finset (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) (B : Finset (Fin n)) : MeasurableSet
      {x : (Fin n → ℝ) × (Fin n → ℝ) |
        (independentKeyTransition A p x.1 x.2).1=some i ∧
        (independentKeyTransition A p x.1 x.2).2.2=B} :=
  (measurableSet_eq_fun (measurable_independentKeyTransition A p).fst measurable_const).inter
    (measurableSet_eq_fun (measurable_independentKeyTransition A p).snd.snd measurable_const)

lemma measurableSet_keySection_joint (A B : Finset (Fin n)) (p : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {z : KeyPairVector n × ℝ |
      z.1∈univ.pi (fun j => keySectionCoordinate A B p i j z.2)} := by
  simp only [Set.mem_pi,Set.mem_univ,forall_true_left,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  have hc : Measurable (fun z : KeyPairVector n × ℝ => (z.1 j).1) :=
    ((measurable_pi_apply j).comp measurable_fst).fst
  have hk : Measurable (fun z : KeyPairVector n × ℝ => (z.1 j).2) :=
    ((measurable_pi_apply j).comp measurable_fst).snd
  unfold keySectionCoordinate
  split_ifs <;> simp only [mem_prod,mem_univ,true_and,and_true,mem_Iic,mem_Iio,mem_Ioi]
  · exact measurableSet_le hc measurable_const
  · exact measurableSet_lt hk measurable_snd
  · exact (measurableSet_lt measurable_const hc).inter
      (measurableSet_lt measurable_snd hk)
  · exact MeasurableSet.univ

lemma lintegral_independentKeyBranch (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j) (i : Fin n) (hi : i∈A) (hB : B⊆A.erase i)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, if (independentKeyTransition A p x.1 x.2).1=some i ∧
        (independentKeyTransition A p x.1 x.2).2.2=B then g (x.2 i) else 0
      ∂(Instance.clocksLaw n).prod (Instance.clocksLaw n))=
      ∫⁻ s, ENNReal.ofReal ((4*p i*plannerWeight B p/plannerWeight A p)*
        s^B.card*(1-s)^((A.erase i).card-B.card))*g s ∂Instance.uniformClock := by
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ≥0∞ := fun x =>
    if (independentKeyTransition A p x.1 x.2).1=some i ∧
      (independentKeyTransition A p x.1 x.2).2.2=B then g (x.2 i) else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_independentKeyBranch A p i B)
      (hg.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_const
  let G : KeyPairVector n × ℝ → ℝ≥0∞ := fun z =>
    if z.1∈univ.pi (fun j => keySectionCoordinate A B p i j z.2) then g z.2 else 0
  have hG : Measurable G := Measurable.ite (measurableSet_keySection_joint A B p i)
    (hg.comp measurable_snd) measurable_const
  change (∫⁻ x, F x ∂(Instance.clocksLaw n).prod (Instance.clocksLaw n))=_
  rw [← (keyPairReplace_measurePreserving i).lintegral_comp hF]
  calc
    _ = ∫⁻ z, G z ∂(keyPairLaw n).prod Instance.uniformClock := by
      apply lintegral_congr_ae
      filter_upwards [keyPairReplace_distinct i] with z hz
      have he := (independentKeyTransition_region A p i hi B hB
        (keyPairReplace i z).1 (keyPairReplace i z).2 hz).trans
        (keyTransitionRegion_replace_iff A B p i hB z.1 z.2)
      dsimp only [F,G]
      simp only [keyPairReplace,Function.update_self] at he ⊢
      by_cases h : z.1∈univ.pi (fun j => keySectionCoordinate A B p i j z.2)
      · simp only [if_pos h,if_pos (he.mpr h)]
      · simp only [if_neg h,if_neg (mt he.mp h)]
    _ = ∫⁻ s, ∫⁻ x, G (x,s) ∂keyPairLaw n ∂Instance.uniformClock :=
      lintegral_prod_symm G hG.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [show ∀ᵐ s ∂Instance.uniformClock,s∈Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc] with s hs
      have hsection : MeasurableSet (univ.pi (fun j => keySectionCoordinate A B p i j s)) :=
        MeasurableSet.univ_pi (fun j => measurableSet_keySectionCoordinate A B p i j s)
      have hmass : keyPairLaw n (univ.pi (fun j => keySectionCoordinate A B p i j s))=
          ENNReal.ofReal ((4*p i*plannerWeight B p/plannerWeight A p)*
            s^B.card*(1-s)^((A.erase i).card-B.card)) := by
        have hh := congrArg ENNReal.ofReal (keySection_probability A B p hp i hi hs)
        rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
          keySectionProbability_density A B p hp i hi hB] at hh
        exact hh
      change (∫⁻ x, (univ.pi (fun j => keySectionCoordinate A B p i j s)).indicator
        (fun _ => g s) x ∂keyPairLaw n)=_
      rw [lintegral_indicator_const hsection,hmass,mul_comm]

end ProphetSecretary.Statistics
