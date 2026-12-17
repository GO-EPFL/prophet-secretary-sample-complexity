import ProphetSecretary.Analysis.SixSampleSeedMap

/-! # Counted decoding of an entire six-sample seed tree -/

open scoped BigOperators

namespace ProphetSecretary.Analysis

variable {Seed Seed' : Type*}

def countedSixSampleTreeMap (F : Seed → Seed' × ℕ) :
    (r : ℕ) → SixSampleTree Seed r → SixSampleTree Seed' r × ℕ
  | 0,.zero => (.zero,1)
  | 1,.one s =>
    let q := Vector.ofFn (fun j : Fin 6 => F (s j))
    (.one (fun j => (q.get j).1),(∑ j : Fin 6,(q.get j).2)+20)
  | r+2,.step p s u l =>
    let prev := Vector.ofFn (fun j : Fin 6 => countedSixSampleTreeMap F (r+1) (p j))
    let seed := Vector.ofFn (fun j : Fin 6 => F (s j))
    let upper := Vector.ofFn (fun j : Fin 6 => countedSixSampleTreeMap F (r+1) (u j))
    let lower := Vector.ofFn (fun j : Fin 6 => countedSixSampleTreeMap F r (l j))
    (.step (fun j => (prev.get j).1) (fun j => (seed.get j).1)
      (fun j => (upper.get j).1) (fun j => (lower.get j).1),
      (∑ j : Fin 6,(prev.get j).2)+(∑ j : Fin 6,(seed.get j).2)+
        (∑ j : Fin 6,(upper.get j).2)+(∑ j : Fin 6,(lower.get j).2)+40)

private lemma sixMapGet {A : Type*} (f : Fin 6 → A) (j : Fin 6) : (Vector.ofFn f).get j=f j := by simp [Vector.get]

lemma countedSixSampleTreeMap_value (F : Seed → Seed' × ℕ) (r : ℕ) (t : SixSampleTree Seed r) :
    (countedSixSampleTreeMap F r t).1=sixSampleTreeMap (fun s => (F s).1) r t := by
  induction t with
  | zero => rfl
  | one s => simp only [countedSixSampleTreeMap,sixSampleTreeMap,sixMapGet]
  | step p s u l hp hu hl => simp only [countedSixSampleTreeMap,sixSampleTreeMap,sixMapGet,hp,hu,hl]

lemma countedSixSampleTreeMap_work (F : Seed → Seed' × ℕ) (W : ℕ) (hW : ∀ s,(F s).2≤W)
    (r : ℕ) (t : SixSampleTree Seed r) :
    (countedSixSampleTreeMap F r t).2≤(W+40)*sixSampleTreeWork r t := by
  induction t with
  | zero => simp only [countedSixSampleTreeMap,sixSampleTreeWork,mul_one]; omega
  | one s =>
    have h := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hW (s j))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
    simp only [countedSixSampleTreeMap,sixSampleTreeWork,sixMapGet]
    omega
  | step p s u l hp hu hl =>
    have hP := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hp j)
    have hU := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hu j)
    have hL := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hl j)
    have hS := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hW (s j))
    simp only [←Finset.mul_sum] at hP hU hL
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hS
    simp only [countedSixSampleTreeMap,sixSampleTreeWork,sixMapGet,Nat.mul_add]
    omega

end ProphetSecretary.Analysis
