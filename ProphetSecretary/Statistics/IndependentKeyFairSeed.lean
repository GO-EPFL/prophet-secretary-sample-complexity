import ProphetSecretary.Statistics.IndependentKeyRounding
import ProphetSecretary.Probability.FairBitUniform

/-! # Exact fair-bit decoding of independent coin and key reservoirs -/

open MeasureTheory
open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability

def keyMapSeed {n : ℕ} {K L : Type*} (f : K → L) (s : (Fin n → K) × (Fin n → K)) :
    (Fin n → L) × (Fin n → L) := (fun j => f (s.1 j),fun j => f (s.2 j))

noncomputable def keySeedProduct (n : ℕ) {K : Type*} [MeasurableSpace K] (μ : Measure K) :
    Measure ((Fin n → K) × (Fin n → K)) := (Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)

instance (n : ℕ) {K : Type*} [MeasurableSpace K] (μ : Measure K) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (keySeedProduct n μ) := by unfold keySeedProduct; infer_instance

lemma measurePreserving_keyMapSeed (n : ℕ) {K L : Type*} [MeasurableSpace K] [MeasurableSpace L]
    {μ : Measure K} {ν : Measure L} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : K → L} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (keyMapSeed (n := n) f) (keySeedProduct n μ) (keySeedProduct n ν) :=
  (measurePreserving_pi (fun _ : Fin n => μ) (fun _ => ν) (fun _ => hf)).prod
    (measurePreserving_pi (fun _ : Fin n => μ) (fun _ => ν) (fun _ => hf))

abbrev IndependentKeyFairSeed (n b : ℕ) := (Fin n → Fin b → Bool) × (Fin n → Fin b → Bool)

noncomputable def independentKeyFairSeedLaw (n b : ℕ) : Measure (IndependentKeyFairSeed n b) :=
  keySeedProduct n (fairBitVectorLaw b)

instance (n b : ℕ) : IsProbabilityMeasure (independentKeyFairSeedLaw n b) := by
  unfold independentKeyFairSeedLaw; infer_instance

def countedIndependentKeyFairSeed {n : ℕ} (b : ℕ) (s : IndependentKeyFairSeed n b) :
    ((Fin n → ℚ) × (Fin n → ℚ)) × ℕ :=
  let q := keyMapSeed (countedDyadicUniform b) s
  (keyMapSeed Prod.fst q,(∑ j : Fin n,(q.1 j).2)+(∑ j : Fin n,(q.2 j).2))

lemma countedIndependentKeyFairSeed_reads {n : ℕ} (b : ℕ) (s : IndependentKeyFairSeed n b) :
    (countedIndependentKeyFairSeed b s).2=2*n*b := by
  simp only [countedIndependentKeyFairSeed,keyMapSeed,countedDyadicUniform_reads,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring

noncomputable def independentKeyFairSeedReal {n : ℕ} (b : ℕ) (s : IndependentKeyFairSeed n b) : IndependentKeySeed n :=
  keyMapSeed (fun x : ℚ => (x:ℝ)) (countedIndependentKeyFairSeed b s).1

noncomputable def independentKeyRoundedSeedLaw (n N : ℕ) (hN : 0<N) : Measure (IndependentKeySeed n) :=
  (independentKeySeedLaw n).map (independentKeyRoundSeed N hN)

instance (n N : ℕ) (hN : 0<N) : IsProbabilityMeasure (independentKeyRoundedSeedLaw n N hN) :=
  Measure.isProbabilityMeasure_map (measurable_independentKeyRoundSeed N hN).aemeasurable

lemma measurePreserving_independentKeyRoundSeed (n N : ℕ) (hN : 0<N) :
    MeasurePreserving (independentKeyRoundSeed (n := n) N hN) (independentKeySeedLaw n)
      (independentKeyRoundedSeedLaw n N hN) := ⟨measurable_independentKeyRoundSeed N hN,rfl⟩

lemma independentKeyRoundedSeedLaw_eq_product (n N : ℕ) (hN : 0<N) :
    independentKeyRoundedSeedLaw n N hN=keySeedProduct n (Instance.uniformClock.map (uniformGridRound N hN)) := by
  let ν := Instance.uniformClock.map (uniformGridRound N hN)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_uniformGridRound N hN).aemeasurable
  have hr : MeasurePreserving (uniformGridRound N hN) Instance.uniformClock ν :=
    ⟨measurable_uniformGridRound N hN,rfl⟩
  exact (measurePreserving_keyMapSeed n hr).map_eq

lemma measurePreserving_independentKeyFairSeedReal (n b : ℕ) :
    MeasurePreserving (independentKeyFairSeedReal (n := n) b) (independentKeyFairSeedLaw n b)
      (independentKeyRoundedSeedLaw n (2^b) (by positivity)) := by
  rw [independentKeyRoundedSeedLaw_eq_product]
  let ν := Instance.uniformClock.map (uniformGridRound (2^b) (by positivity))
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_uniformGridRound _ _).aemeasurable
  have hd : MeasurePreserving (fun bits => ((countedDyadicUniform b bits).1:ℝ)) (fairBitVectorLaw b) ν :=
    ⟨measurable_of_countable _,map_countedDyadicUniform b⟩
  exact measurePreserving_keyMapSeed n hd

end ProphetSecretary.Statistics
