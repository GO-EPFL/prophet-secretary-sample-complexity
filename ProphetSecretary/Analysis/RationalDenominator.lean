import ProphetSecretary.Analysis.RationalHeight
import Mathlib.Algebra.GCDMonoid.Basic

/-! # A common denominator for rational arithmetic -/

open scoped BigOperators
namespace ProphetSecretary.Analysis

def DenominatorDivides (q : ℚ) (D : ℕ) : Prop := q.den∣D

lemma DenominatorDivides.mono {q : ℚ} {D E : ℕ} (hq : DenominatorDivides q D) (hDE : D∣E) :
    DenominatorDivides q E := hq.trans hDE
lemma denominatorDivides_zero (D : ℕ) : DenominatorDivides 0 D := by simp [DenominatorDivides]
lemma denominatorDivides_intCast (z : ℤ) (D : ℕ) : DenominatorDivides (z:ℚ) D := by simp [DenominatorDivides]
lemma denominatorDivides_natCast (z D : ℕ) : DenominatorDivides (z:ℚ) D := by simp [DenominatorDivides]

lemma DenominatorDivides.add {q r : ℚ} {D : ℕ} (hq : DenominatorDivides q D) (hr : DenominatorDivides r D) :
    DenominatorDivides (q+r) D := (Rat.add_den_dvd_lcm q r).trans (Nat.lcm_dvd hq hr)
lemma DenominatorDivides.sub {q r : ℚ} {D : ℕ} (hq : DenominatorDivides q D) (hr : DenominatorDivides r D) :
    DenominatorDivides (q-r) D := (Rat.sub_den_dvd_lcm q r).trans (Nat.lcm_dvd hq hr)
lemma DenominatorDivides.neg {q : ℚ} {D : ℕ} (hq : DenominatorDivides q D) :
    DenominatorDivides (-q) D := by simpa only [DenominatorDivides,Rat.neg_den] using hq
lemma DenominatorDivides.mul {q r : ℚ} {D E : ℕ} (hq : DenominatorDivides q D) (hr : DenominatorDivides r E) :
    DenominatorDivides (q*r) (D*E) := (Rat.mul_den_dvd q r).trans (Nat.mul_dvd_mul hq hr)
lemma DenominatorDivides.min {q r : ℚ} {D : ℕ} (hq : DenominatorDivides q D) (hr : DenominatorDivides r D) :
    DenominatorDivides (min q r) D := by rcases min_choice q r with h | h <;> rw [h] <;> assumption
lemma DenominatorDivides.max {q r : ℚ} {D : ℕ} (hq : DenominatorDivides q D) (hr : DenominatorDivides r D) :
    DenominatorDivides (max q r) D := by rcases max_choice q r with h | h <;> rw [h] <;> assumption

lemma denominatorDivides_sum {ι : Type*} (s : Finset ι) (f : ι→ℚ) (D : ℕ)
    (h : ∀ i∈s,DenominatorDivides (f i) D) : DenominatorDivides (∑ i∈s,f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using denominatorDivides_zero D
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma denominatorDivides_list_sum (l : List ℚ) (D : ℕ) (h : ∀ q∈l,DenominatorDivides q D) :
    DenominatorDivides l.sum D := by
  induction l with
  | nil => exact denominatorDivides_zero D
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

lemma denominatorDivides_inv_nat (n : ℕ) : DenominatorDivides ((n:ℚ)⁻¹) n := by
  by_cases hn : n=0
  · simp [hn,DenominatorDivides]
  · unfold DenominatorDivides
    rw [Rat.den_inv_of_ne_zero (by exact_mod_cast hn)]
    simp

lemma DenominatorDivides.lift_power {q : ℚ} {D : ℕ} (hq : DenominatorDivides q D) (r : ℕ) :
    DenominatorDivides q (D^(r+1)) := hq.mono (by simpa only [pow_one] using pow_dvd_pow D (by omega : 1≤r+1))

lemma DenominatorDivides.mul_power {q r : ℚ} {D a : ℕ}
    (hq : DenominatorDivides q D) (hr : DenominatorDivides r (D^a)) :
    DenominatorDivides (q*r) (D^(a+1)) := by
  simpa only [pow_succ,mul_comm D] using hq.mul hr

end ProphetSecretary.Analysis

namespace ProphetSecretary.Analysis
open scoped BigOperators

lemma denominatorDivides_inv (q : ℚ) : DenominatorDivides q⁻¹ q.num.natAbs := by
  by_cases hq : q=0
  · simp [hq,DenominatorDivides]
  · unfold DenominatorDivides
    rw [Rat.den_inv_of_ne_zero hq]

lemma denominatorDivides_prod {ι : Type*} (s : Finset ι) (f : ι→ℚ) (D : ι→ℕ)
    (h : ∀ i∈s,DenominatorDivides (f i) (D i)) :
    DenominatorDivides (∏ i∈s,f i) (∏ i∈s,D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DenominatorDivides]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end ProphetSecretary.Analysis

namespace ProphetSecretary.Analysis

lemma DenominatorDivides.unitClamp {q : ℚ} {D : ℕ} (hq : DenominatorDivides q D) :
    DenominatorDivides (Max.max 0 (Min.min 1 q)) D := by
  have h1 : DenominatorDivides (1:ℚ) D := by simpa only [Nat.cast_one] using denominatorDivides_natCast 1 D
  exact (denominatorDivides_zero D).max (h1.min hq)

lemma DenominatorDivides.durationClamp {q : ℚ} {D : ℕ} (hq : DenominatorDivides q D) :
    DenominatorDivides (Max.max 0 (Min.min 4 q)) D := by
  have h4 : DenominatorDivides (4:ℚ) D := by simpa only [Nat.cast_ofNat] using denominatorDivides_natCast 4 D
  exact (denominatorDivides_zero D).max (h4.min hq)

end ProphetSecretary.Analysis
