import ProphetSecretary.FixedHorizon.PaddedReplay
import ProphetSecretary.Analysis.PolynomialWorkBound

/-! # Work for all real observations after a single padded preparation

The sorting cost for the real clocks is charged separately. The padded
cache reserves one clock per identity, including all dummy clocks.
Dummy samples are constants, and the request scan visits only real rows.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Padded
open ProphetSecretary.Model ProphetSecretary.Probability
open ProphetSecretary.Model.ZeroSimulation

noncomputable section
variable {n N m k : ℕ}

open ProphetSecretary.Analysis

def envelope (a B : ℕ) :=
  B + (10*(a+1)^2+3*a+2+5*(a+1)^2+3) + 12*(a+1)^2 +
    a*(a*(B+historyWork a+4)+1+B+historyWork a+6*a+8+10*(a+1)^2+3*a+2)

lemma envelope_polynomial (C k : ℕ) :
    ∃ D q : ℕ, ∀ a : ℕ, 0 < a → envelope a (C*a^k) ≤ D*a^q := by
  let size := fun a : {x : ℕ // 0 < x} => a.1
  have hs : ∀ a, 0 < size a := fun a => a.2
  let c := HasPolynomialWorkBound.const size
  have h := HasPolynomialWorkBound.size size
  have hb := (c C).mul (h.pow k)
  have hr := (HasPolynomialWorkBound.add hs h (c 1)).pow 2
  have hw := HasPolynomialWorkBound.add hs ((c 10).mul (HasPolynomialWorkBound.add hs h (c 1))) (c 6)
  have hc := (c 10).mul hr
  have h3 := (c 3).mul h
  have hsort := HasPolynomialWorkBound.add hs (HasPolynomialWorkBound.add hs
    (HasPolynomialWorkBound.add hs (HasPolynomialWorkBound.add hs hc h3) (c 2))
      ((c 5).mul hr)) (c 3)
  have h0 := h.mul (HasPolynomialWorkBound.add hs (HasPolynomialWorkBound.add hs hb hw) (c 4))
  have h1 := HasPolynomialWorkBound.add hs (HasPolynomialWorkBound.add hs
    (HasPolynomialWorkBound.add hs h0 (c 1)) hb) hw
  have h2 := HasPolynomialWorkBound.add hs (HasPolynomialWorkBound.add hs h1 ((c 6).mul h)) (c 8)
  have h4 := h.mul (HasPolynomialWorkBound.add hs (HasPolynomialWorkBound.add hs
    (HasPolynomialWorkBound.add hs h2 hc) h3) (c 2))
  obtain ⟨D,q,hq⟩ := HasPolynomialWorkBound.add hs (HasPolynomialWorkBound.add hs
    (HasPolynomialWorkBound.add hs hb hsort) ((c 12).mul hr)) h4
  exact ⟨D,q,fun a ha => hq ⟨a,ha⟩⟩

lemma envelope_le {B b a x y w : ℕ} (hB : b ≤ B) (ha : n+N+m+2 = a)
    (hx : x ≤ B) (hy : y ≤ 10*(n+1)^2+3*n+2+5*(n+1)^2+3)
    (hw : w ≤ n*callbackCost n N b) :
    x + y + 12*(n+N+1)*(m+1) + w ≤ envelope a B := by
  have hn : n ≤ a := by omega
  have hN : N ≤ a := by omega
  have hm : m ≤ a := by omega
  have hl : n+N ≤ a := by omega
  unfold envelope
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.add_le_add hx (hy.trans (by gcongr))
    · rw [pow_two,←mul_assoc]
      gcongr
  · apply hw.trans
    unfold callbackCost historyWork
    gcongr

end

end ProphetSecretary.FixedHorizon.Padded
