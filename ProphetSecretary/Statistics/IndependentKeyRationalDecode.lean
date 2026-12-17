import ProphetSecretary.Statistics.IndependentKeyFairSeed
import ProphetSecretary.Statistics.PlannerRationalDecode

/-! # Stored arithmetic decoding of the independent coin and key vectors -/

open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Probability

variable {n : ℕ}

def countedStoredIndependentKeyFairSeed (b : ℕ) (s : IndependentKeyFairSeed n b) :
    ((Fin n → ℚ) × (Fin n → ℚ)) × ℕ :=
  let coin := Vector.ofFn (fun i : Fin n => countedStoredDyadicUniform b (s.1 i))
  let key := Vector.ofFn (fun i : Fin n => countedStoredDyadicUniform b (s.2 i))
  ((fun i => (coin.get i).1,fun i => (key.get i).1),
    (∑ i : Fin n,(coin.get i).2)+(∑ i : Fin n,(key.get i).2)+6*n+3)

private lemma keyGet {A : Type*} (f : Fin n → A) (i : Fin n) : (Vector.ofFn f).get i=f i := by simp [Vector.get]

lemma countedStoredIndependentKeyFairSeed_value (b : ℕ) (s : IndependentKeyFairSeed n b) :
    (countedStoredIndependentKeyFairSeed b s).1=(countedIndependentKeyFairSeed b s).1 := by
  simp only [countedStoredIndependentKeyFairSeed,keyGet,countedStoredDyadicUniform_value,
    countedIndependentKeyFairSeed,keyMapSeed]

lemma countedStoredIndependentKeyFairSeed_work (b : ℕ) (s : IndependentKeyFairSeed n b) :
    (countedStoredIndependentKeyFairSeed b s).2≤40*(n+1)*(b+1) := by
  simp only [countedStoredIndependentKeyFairSeed,keyGet,countedStoredDyadicUniform_work,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  nlinarith

lemma countedStoredIndependentKeyFairSeed_ratCast (b : ℕ) (s : IndependentKeyFairSeed n b) :
    keyMapSeed (fun x : ℚ => (x:ℝ)) (countedStoredIndependentKeyFairSeed b s).1=independentKeyFairSeedReal b s := by
  rw [countedStoredIndependentKeyFairSeed_value]
  rfl

end ProphetSecretary.Statistics
