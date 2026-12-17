import ProphetSecretary.Statistics.IndependentKeyEvents
import ProphetSecretary.Statistics.IndependentKeyDensity
import ProphetSecretary.Model.ClockReplacement

/-! # Independent candidate-key replacement and rectangular sections -/

open MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model

variable {n : ℕ}

abbrev KeyPairVector (n : ℕ) := Fin n → ℝ × ℝ

noncomputable def keyPairLaw (n : ℕ) : Measure (KeyPairVector n) :=
  Measure.pi (fun _ => Instance.uniformClock.prod Instance.uniformClock)

instance : IsProbabilityMeasure (keyPairLaw n) := by unfold keyPairLaw; infer_instance

def keyPairSeed (x : KeyPairVector n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun j => (x j).1, fun j => (x j).2)

lemma keyPairSeed_measurePreserving : MeasurePreserving (keyPairSeed (n := n))
    (keyPairLaw n) ((Instance.clocksLaw n).prod (Instance.clocksLaw n)) :=
  measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => Instance.uniformClock) (fun _ => Instance.uniformClock)

def keyPairReplace (i : Fin n) (x : KeyPairVector n × ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun j => (x.1 j).1, Function.update (fun j => (x.1 j).2) i x.2)

lemma keyPairReplace_measurePreserving (i : Fin n) :
    MeasurePreserving (keyPairReplace i) ((keyPairLaw n).prod Instance.uniformClock)
      ((Instance.clocksLaw n).prod (Instance.clocksLaw n)) := by
  have h₁ := (keyPairSeed_measurePreserving (n := n)).prod (MeasurePreserving.id Instance.uniformClock)
  have h₂ := measurePreserving_prodAssoc (Instance.clocksLaw n) (Instance.clocksLaw n) Instance.uniformClock
  have h₃ := (MeasurePreserving.id (Instance.clocksLaw n)).prod
    (measurePreserving_replaceCoordinate (fun _ : Fin n => Instance.uniformClock) i)
  exact h₃.comp (h₂.comp h₁)

lemma keyPairReplace_distinct (i : Fin n) :
    ∀ᵐ x ∂(keyPairLaw n).prod Instance.uniformClock,
      Function.Injective (keyPairReplace i x).2 := by
  exact ((measurePreserving_snd : MeasurePreserving Prod.snd
    ((Instance.clocksLaw n).prod (Instance.clocksLaw n)) (Instance.clocksLaw n)).comp
    (keyPairReplace_measurePreserving i)).quasiMeasurePreserving.ae Instance.clocks_pairwise_distinct

lemma keyTransitionRegion_replace_iff (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) (hB : B⊆A.erase i) (x : KeyPairVector n) (s : ℝ) :
    keyTransitionRegion A p i B (keyPairReplace i (x,s)).1 (keyPairReplace i (x,s)).2 ↔
      x∈univ.pi (fun j => keySectionCoordinate A B p i j s) := by
  have hiB : i∉B := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
  simp only [keyTransitionRegion,keyPairReplace,Function.update_self,Set.mem_pi,Set.mem_univ,
    forall_true_left]
  constructor
  · rintro ⟨hcoin,hLow,hHigh⟩ j
    unfold keySectionCoordinate
    split_ifs with hji hjB hjA
    · subst j; exact ⟨hcoin,mem_univ _⟩
    · have hne := (Finset.mem_erase.mp (hB hjB)).1
      exact ⟨mem_univ _,by simpa only [Function.update_of_ne hne,mem_Iio] using hLow j hjB⟩
    · have hOut : j∈A.erase i \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hji,hjA⟩,hjB⟩
      exact ⟨(hHigh j hOut).1,by simpa only [Function.update_of_ne hji,mem_Ioi] using (hHigh j hOut).2⟩
    · trivial
  · intro h
    have hcoin := h i
    simp only [keySectionCoordinate,ite_true,mem_prod,mem_Iic,mem_univ,and_true] at hcoin
    refine ⟨hcoin,?_,?_⟩
    · intro j hj
      have hji := (Finset.mem_erase.mp (hB hj)).1
      have hL := h j
      simpa only [keySectionCoordinate,hji,if_false,hj,if_true,mem_prod,mem_univ,
        true_and,mem_Iio,Function.update_of_ne hji] using hL
    · intro j hj
      have hja := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).2
      have hji := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
      have hjB := (Finset.mem_sdiff.mp hj).2
      have hH := h j
      simpa only [keySectionCoordinate,plannerMembershipProbability,hji,if_false,hjB,hja,if_true,mem_prod,mem_Ioi,
        Function.update_of_ne hji] using hH

end ProphetSecretary.Statistics
