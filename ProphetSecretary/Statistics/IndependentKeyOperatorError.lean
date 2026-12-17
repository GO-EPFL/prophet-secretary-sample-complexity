import ProphetSecretary.Statistics.IndependentKeyGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-! # The rounded independent-key expectation error -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n : ℕ}

noncomputable def independentKeyRoundedTransition (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) (s : IndependentKeySeed n) : PlannerUniformOutput n :=
  independentKeyTransition A p (independentKeyRoundSeed N hN s).1 (independentKeyRoundSeed N hN s).2

lemma measurable_independentKeyRoundedTransition (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) : Measurable (independentKeyRoundedTransition A p N hN) :=
  (measurable_independentKeyTransition A p).comp (measurable_independentKeyRoundSeed N hN)

lemma independentKeyRoundedExpectation_error (A : Finset (Fin n)) (p : Fin n → ℝ)
    (N : ℕ) (hN : 0<N) (f : PlannerUniformOutput n → ℝ) (hf : Measurable f)
    (hb : ∀ o,0≤f o ∧ f o≤1)
    (hlip : ∀ (i : Option (Fin n)) (B : Finset (Fin n)) (s t : ℝ),
      s∈Icc (0:ℝ) 1 → t∈Icc (0:ℝ) 1 → |f (i,s,B)-f (i,t,B)|≤4*|s-t|) :
    |(∫ s, f (independentKeyTransition A p s.1 s.2) ∂independentKeySeedLaw n)-
      (∫ s, f (independentKeyRoundedTransition A p N hN s) ∂independentKeySeedLaw n)|≤
      (4+((A.card:ℝ)+1)^2)/(N:ℝ) := by
  let μ := independentKeySeedLaw n
  let E := keyCoinRoundingEvent A p N hN ∪ keyCollisionRoundingEvent A N hN
  let L := fun s : IndependentKeySeed n => f (independentKeyTransition A p s.1 s.2)
  let R := fun s : IndependentKeySeed n => f (independentKeyRoundedTransition A p N hN s)
  have hE : MeasurableSet E := (measurableSet_keyCoinRoundingEvent A p N hN).union
    (measurableSet_keyCollisionRoundingEvent A N hN)
  have hInt (g : IndependentKeySeed n → ℝ) (hg : Measurable g)
      (hbg : ∀ s,0≤g s ∧ g s≤1) : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hbg s).1]; exact (hbg s).2))
  have hL : Integrable L μ := hInt L (hf.comp (measurable_independentKeyTransition A p)) (fun s => hb _)
  have hR : Integrable R μ := hInt R (hf.comp (measurable_independentKeyRoundedTransition A p N hN)) (fun s => hb _)
  have hUnit : ∀ᵐ s ∂μ,∀ j,s.2 j∈Icc (0:ℝ) 1 :=
    (measurePreserving_snd : MeasurePreserving Prod.snd μ (Instance.clocksLaw n)).quasiMeasurePreserving.ae
      Instance.clocks_mem_unitInterval
  have hpoint : ∀ᵐ s ∂μ,|L s-R s|≤E.indicator 1 s+4*(1/(N:ℝ)) := by
    filter_upwards [hUnit] with s hs
    let a := independentKeyTransition A p s.1 s.2
    let b := independentKeyRoundedTransition A p N hN s
    change |f a-f b|≤_
    by_cases he : s∈E
    · have hd : |f a-f b|≤1 := abs_le.mpr
        ⟨by linarith [(hb a).1,(hb b).2],by linarith [(hb a).2,(hb b).1]⟩
      rw [Set.indicator_of_mem he,Pi.one_apply]
      exact hd.trans (le_add_of_nonneg_right (by positivity))
    · have hdisc := keyRoundingEvent_discrete_eq A p N hN s he
      have hI : a.1=b.1 := congrArg (fun q : Option (Fin n) × Finset (Fin n) => q.1) hdisc
      have hB : a.2.2=b.2.2 := congrArg (fun q : Option (Fin n) × Finset (Fin n) => q.2) hdisc
      have hfrac : |a.2.1-b.2.1|≤1/(N:ℝ) :=
        independentKeyTransition_fraction_round_error A p N hN s hs hI
      have ha : a.2.1∈Icc (0:ℝ) 1 := independentKeyTransition_fraction_mem A p s.1 s.2 (fun j _ => hs j)
      have hb' : b.2.1∈Icc (0:ℝ) 1 := independentKeyTransition_fraction_mem A p _ _
        (fun j _ => uniformGridRound_mem N hN (s.2 j))
      rw [Set.indicator_of_notMem he,zero_add]
      calc
        _ = |f (a.1,a.2.1,a.2.2)-f (a.1,b.2.1,a.2.2)| := by
          change |f (a.1,a.2.1,a.2.2)-f (b.1,b.2.1,b.2.2)|=_
          rw [←hI,←hB]
        _ ≤ 4*|a.2.1-b.2.1| := hlip _ _ _ _ ha hb'
        _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by norm_num)
  have hIE : Integrable (E.indicator (1 : IndependentKeySeed n → ℝ)) μ := (integrable_const 1).indicator hE
  have hIR := hIE.add (integrable_const (4*(1/(N:ℝ))))
  change |(∫ s,L s ∂μ)-(∫ s,R s ∂μ)|≤_
  calc
    _ = |∫ s,L s-R s ∂μ| := by rw [integral_sub hL hR]
    _ ≤ ∫ s,|L s-R s| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ s,E.indicator 1 s+4*(1/(N:ℝ)) ∂μ := integral_mono_ae (hL.sub hR).abs hIR hpoint
    _ = μ.real E+4*(1/(N:ℝ)) := by
      rw [integral_add hIE (integrable_const _),integral_indicator_one hE]
      simp
    _ ≤ ((A.card:ℝ)+1)^2/N+4*(1/(N:ℝ)) :=
      add_le_add (keyRoundingEvent_probability A p N hN) le_rfl
    _ = _ := by ring

end ProphetSecretary.Statistics
