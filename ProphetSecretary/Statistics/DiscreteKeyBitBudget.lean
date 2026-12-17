import ProphetSecretary.Statistics.Implementation.BinaryDiscreteKeyCalls
import ProphetSecretary.Statistics.Implementation.DiscreteBitInputs
import ProphetSecretary.Analysis.PolynomialWorkBound

/-! # A hard independent-bit budget for the complete discrete seed arrays -/

open scoped BigOperators
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n m J : ℕ}

noncomputable def FairCallSchedule.keyBitBudget (s : FairCallSchedule) (n : ℕ) : ℕ :=
  confidenceCopyCount (s.failure:ℝ) s.realConfidence * 13^s.level * (2*n*s.bits)

noncomputable def FairCallSchedule.keyBits (s : FairCallSchedule) (seed : s.KeySeed n) : ℕ :=
  scalarKeyFairReads s.bits s.level seed

lemma FairCallSchedule.keyBits_le (s : FairCallSchedule) (seed : s.KeySeed n) :
    s.keyBits seed≤s.keyBitBudget n := scalarKeyFairReads_le _ _ _

noncomputable def discreteKeyBits (T P : FairCallSchedule) (b : ℕ)
    (seed : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) : ℕ :=
  (∑ j : Fin (J+1),T.keyBits (seed.1 j))+
    (∑ l : Fin m,∑ kj : Fin n × Fin (J+1),P.keyBits ((seed.2.1 l).2.1 kj))+
    (∑ kj : Fin n × Fin (J+1),P.keyBits (seed.2.2.2 kj))+
    (m+1)*n*b+m*b

noncomputable def discreteKeyBitBudget (T P : FairCallSchedule) (n m J b : ℕ) : ℕ :=
  (J+1)*T.keyBitBudget n+(m+1)*n*(J+1)*P.keyBitBudget n+(m+1)*n*b+m*b

lemma discreteKeyBits_le (T P : FairCallSchedule) (b : ℕ)
    (seed : DiscreteCalibrationBits n m J b (T.KeySeed n) (P.KeySeed n)) :
    discreteKeyBits T P b seed≤discreteKeyBitBudget T P n m J b := by
  have hT : (∑ j : Fin (J+1),T.keyBits (seed.1 j))≤(J+1)*T.keyBitBudget n := by
    calc
      _ ≤ ∑ _j : Fin (J+1),T.keyBitBudget n := Finset.sum_le_sum (fun j _ => T.keyBits_le (seed.1 j))
      _ = _ := by simp
  have hP (l : Fin m) : (∑ kj : Fin n × Fin (J+1),P.keyBits ((seed.2.1 l).2.1 kj))≤
      n*(J+1)*P.keyBitBudget n := by
    calc
      _ ≤ ∑ _kj : Fin n × Fin (J+1),P.keyBitBudget n :=
        Finset.sum_le_sum (fun kj _ => P.keyBits_le ((seed.2.1 l).2.1 kj))
      _ = _ := by simp [Fintype.card_prod]
  have hOn : (∑ kj : Fin n × Fin (J+1),P.keyBits (seed.2.2.2 kj))≤n*(J+1)*P.keyBitBudget n := by
    calc
      _ ≤ ∑ _kj : Fin n × Fin (J+1),P.keyBitBudget n :=
        Finset.sum_le_sum (fun kj _ => P.keyBits_le (seed.2.2.2 kj))
      _ = _ := by simp [Fintype.card_prod]
  have hVal : (∑ l : Fin m,∑ kj : Fin n × Fin (J+1),P.keyBits ((seed.2.1 l).2.1 kj))≤
      m*(n*(J+1)*P.keyBitBudget n) := by
    calc
      _ ≤ ∑ _l : Fin m,n*(J+1)*P.keyBitBudget n := Finset.sum_le_sum (fun l _ => hP l)
      _ = _ := by simp
  dsimp only [discreteKeyBits,discreteKeyBitBudget]
  calc
    _ ≤ (J+1)*T.keyBitBudget n+m*(n*(J+1)*P.keyBitBudget n)+n*(J+1)*P.keyBitBudget n+
        (m+1)*n*b+m*b := by omega
    _ = _ := by ring

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Analysis ProphetSecretary.Probability

lemma discreteKeyBitBudget_polynomial {α : Type*} {N n m J b : α→ℕ} {T P : α→FairCallSchedule}
    (hN : ∀ x,0<N x) (hn : HasPolynomialWorkBound N n) (hm : HasPolynomialWorkBound N m)
    (hJ : HasPolynomialWorkBound N J) (hb : HasPolynomialWorkBound N b)
    (hbT : HasPolynomialWorkBound N (fun x => (T x).bits))
    (hbP : HasPolynomialWorkBound N (fun x => (P x).bits))
    (hcT : HasPolynomialWorkBound N (fun x => confidenceCopyCount ((T x).failure:ℝ) (T x).realConfidence))
    (hcP : HasPolynomialWorkBound N (fun x => confidenceCopyCount ((P x).failure:ℝ) (P x).realConfidence))
    (heT : HasPolynomialWorkBound N (fun x => 13^(T x).level))
    (heP : HasPolynomialWorkBound N (fun x => 13^(P x).level)) :
    HasPolynomialWorkBound N (fun x => discreteKeyBitBudget (T x) (P x) (n x) (m x) (J x) (b x)) := by
  let c := HasPolynomialWorkBound.const N
  let add {F G : α→ℕ} (hF : HasPolynomialWorkBound N F) (hG : HasPolynomialWorkBound N G) :=
    HasPolynomialWorkBound.add hN hF hG
  let mul := @HasPolynomialWorkBound.mul α N
  let hT := mul (mul hcT heT) (mul (mul (c 2) hn) hbT)
  let hP := mul (mul hcP heP) (mul (mul (c 2) hn) hbP)
  exact add (add (add (mul (add hJ (c 1)) hT)
    (mul (mul (mul (add hm (c 1)) hn) (add hJ (c 1))) hP))
    (mul (mul (add hm (c 1)) hn) hb)) (mul hm hb)

end ProphetSecretary.Statistics.Calibration
