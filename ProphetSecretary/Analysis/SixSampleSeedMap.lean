import ProphetSecretary.Analysis.SixSampleLaw
import ProphetSecretary.Analysis.MultilevelSeedMap

/-! # Mapping independent transition seeds throughout six-sample trees -/

open MeasureTheory
open scoped BigOperators

namespace ProphetSecretary.Analysis

def sixSampleTreeMap {Seed Seed' : Type*} (f : Seed → Seed') :
    (r : ℕ) → SixSampleTree Seed r → SixSampleTree Seed' r
  | 0,.zero => .zero
  | 1,.one s => .one (fun j => f (s j))
  | r+2,.step p s u l => .step (fun j => sixSampleTreeMap f (r+1) (p j)) (fun j => f (s j))
      (fun j => sixSampleTreeMap f (r+1) (u j)) (fun j => sixSampleTreeMap f r (l j))

lemma sixSampleTreeMap_comp {Seed Seed' Seed'' : Type*} (f : Seed → Seed') (g : Seed' → Seed'')
    (r : ℕ) (t : SixSampleTree Seed r) :
    sixSampleTreeMap g r (sixSampleTreeMap f r t)=sixSampleTreeMap (g ∘ f) r t := by
  induction t with
  | zero => rfl
  | one s => rfl
  | step p s u l hp hu hl => simp only [sixSampleTreeMap,hp,hu,hl,Function.comp_apply]

lemma sixSampleEstimate_mapSeed {State Seed Seed' Transition Value : Type*} [Field Value]
    (D : MultilevelRecursion State Seed' Transition Value) (f : Seed → Seed')
    (r : ℕ) (x : State) (t : SixSampleTree Seed r) :
    sixSampleEstimate (D.mapSeed f) r x t=sixSampleEstimate D r x (sixSampleTreeMap f r t) := by
  induction t generalizing x with
  | zero => rfl
  | one s => rfl
  | step p s u l hp hu hl =>
    simp only [MultilevelRecursion.mapSeed] at hp hu hl
    simp only [sixSampleEstimate,sixSampleTreeMap,MultilevelRecursion.mapSeed,hp,hu,hl]

lemma sixSampleTreeMap_work {Seed Seed' : Type*} (f : Seed → Seed') (r : ℕ) (t : SixSampleTree Seed r) :
    sixSampleTreeWork r (sixSampleTreeMap f r t)=sixSampleTreeWork r t := by
  induction t with
  | zero => rfl
  | one s => rfl
  | step p s u l hp hu hl => simp only [sixSampleTreeWork,sixSampleTreeMap,hp,hu,hl]

theorem measurePreserving_sixSampleTreeMap {Seed Seed' : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Seed'] {μ : Measure Seed} {ν : Measure Seed'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Seed → Seed'}
    (hf : MeasurePreserving f μ ν) (r : ℕ) :
    MeasurePreserving (sixSampleTreeMap f r) (sixSampleTreeLaw μ r) (sixSampleTreeLaw ν r) := by
  induction r using Nat.twoStepInduction with
  | zero =>
    have he : sixSampleTreeMap f 0=fun _ => SixSampleTree.zero := by funext t; cases t; rfl
    rw [he,sixSampleTreeLaw,sixSampleTreeLaw]
    exact ⟨measurable_const,Measure.map_dirac' (measurable_const (a := SixSampleTree.zero)) _⟩
  | one =>
    have hPi := measurePreserving_pi (fun _ : Fin 6 => μ) (fun _ => ν) (fun _ => hf)
    have hOut := (sixSampleOne_measurePreserving ν).symm (sixSampleOneMeasurableEquiv Seed')
    have hAll := hOut.comp (hPi.comp (sixSampleOne_measurePreserving μ))
    convert hAll using 1
    funext t
    cases t
    rfl
  | more r hLower hUpper =>
    have hp := measurePreserving_pi (fun _ : Fin 6 => sixSampleTreeLaw μ (r+1))
      (fun _ => sixSampleTreeLaw ν (r+1)) (fun _ => hUpper)
    have hPair := hf.prod (hUpper.prod hLower)
    have hRows := measurePreserving_pi
      (fun _ : Fin 6 => μ.prod ((sixSampleTreeLaw μ (r+1)).prod (sixSampleTreeLaw μ r)))
      (fun _ => ν.prod ((sixSampleTreeLaw ν (r+1)).prod (sixSampleTreeLaw ν r))) (fun _ => hPair)
    have hOut := (sixSampleStep_measurePreserving ν r).symm (sixSampleStepMeasurableEquiv Seed' r)
    have hAll := hOut.comp ((hp.prod hRows).comp (sixSampleStep_measurePreserving μ r))
    convert hAll using 1
    funext t
    cases t
    rfl

def sixSampleTreeSeedCount {Seed : Type*} : (r : ℕ) → SixSampleTree Seed r → ℕ
  | 0,.zero => 0
  | 1,.one _ => 6
  | r+2,.step p _ u l => 6+(∑ j : Fin 6,sixSampleTreeSeedCount (r+1) (p j))+
      (∑ j : Fin 6,sixSampleTreeSeedCount (r+1) (u j))+(∑ j : Fin 6,sixSampleTreeSeedCount r (l j))

lemma sixSampleTreeSeedCount_le_work {Seed : Type*} (r : ℕ) (t : SixSampleTree Seed r) :
    sixSampleTreeSeedCount r t≤sixSampleTreeWork r t := by
  induction t with
  | zero => simp only [sixSampleTreeSeedCount,sixSampleTreeWork]; omega
  | one s => simp only [sixSampleTreeSeedCount,sixSampleTreeWork]; omega
  | step p s u l hp hu hl =>
    have hp' := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hp j)
    have hu' := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hu j)
    have hl' := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hl j)
    simp only [sixSampleTreeSeedCount,sixSampleTreeWork]
    omega

lemma sixSampleTreeSeedCount_le {Seed : Type*} (r : ℕ) (t : SixSampleTree Seed r) :
    sixSampleTreeSeedCount r t≤13^r := (sixSampleTreeSeedCount_le_work r t).trans (sixSampleTreeWork_le r t)

end ProphetSecretary.Analysis
