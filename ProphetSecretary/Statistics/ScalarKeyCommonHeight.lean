import ProphetSecretary.Statistics.ScalarKeyCommonDenominator
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial-in-depth representation length

The common denominator has polynomial bit length in the input dimensions
and `bR`. Its `(R+1)`-st power and the linear absolute-value bound therefore
give polynomial bit length in the recursion depth, rather than tree size.
-/

open scoped BigOperators
namespace ProphetSecretary.Analysis

lemma rationalHeight_of_denominator_abs {q : ℚ} {D A B : ℕ}
    (hDen : q.den≤2^D) (hAbs : |q|≤(A:ℚ)) (hA : A≤2^B) : RationalHeight q (D+B) := by
  have hd : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have hCanon : (q.num:ℚ)=q*(q.den:ℚ) := (div_eq_iff hd).mp q.num_div_den
  have hNum : (q.num.natAbs:ℚ)=|q| *(q.den:ℚ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,hCanon,abs_mul]
    have hDenAbs : |(q.den:ℚ)|=(q.den:ℚ) := abs_of_nonneg (Nat.cast_nonneg q.den)
    rw [hDenAbs]
  have hN : (q.num.natAbs:ℚ)≤((2^(D+B):ℕ):ℚ) := by
    rw [hNum,pow_add,Nat.cast_mul]
    have hBound : |q| *(q.den:ℚ)≤((2^B:ℕ):ℚ)*((2^D:ℕ):ℚ) :=
      mul_le_mul (hAbs.trans (by exact_mod_cast hA)) (by exact_mod_cast hDen)
        (Nat.cast_nonneg _) (by positivity)
    exact hBound.trans_eq (by ring)
  exact ⟨by exact_mod_cast hN,hDen.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

end ProphetSecretary.Analysis

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n : ℕ}

private lemma nat_prod_pow_bound (f : Fin n→ℕ) (B : ℕ) (hf : ∀ i,f i≤2^B) :
    (∏ i : Fin n,f i)≤2^(n*B) := by
  calc
    _ ≤ ∏ _i : Fin n,2^B := Finset.prod_le_prod' (fun i _ => hf i)
    _ = (2^B)^n := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = _ := by rw [←pow_mul,Nat.mul_comm]

def keyDenominatorHeight (n m Y P Pp U Z b R : ℕ) : ℕ :=
  5+n*(m*Y)+n*P+n*(Pp+3)+Z+U+R*b

lemma keyObservationDenominator_le_pow (rows : Vector (List ℚ) n) (m Y : ℕ)
    (hRows : ∀ i,(rows.get i).length≤m) (hY : ∀ i q,q∈rows.get i → RationalHeight q Y) :
    keyObservationDenominator rows≤2^(n*(m*Y)) := by
  have hRow : ∀ l : List ℚ,(∀ q∈l,RationalHeight q Y) → (l.map Rat.den).prod≤2^(l.length*Y) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have ht := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      have ha := (hl a List.mem_cons_self).2
      change a.den*(l.map Rat.den).prod≤2^((l.length+1)*Y)
      calc
        _ ≤2^Y*2^(l.length*Y) := Nat.mul_le_mul ha ht
        _ = _ := by rw [←pow_add]; congr 1; ring
  apply nat_prod_pow_bound
  intro i
  exact (hRow (rows.get i) (hY i)).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right Y (hRows i)))

lemma keyPositiveDenominator_le_pow (rows : Vector (List ℚ) n) (P : ℕ)
    (hRows : ∀ i,(rows.get i).length≤2^P) : keyPositiveDenominator rows≤2^(n*P) := by
  apply nat_prod_pow_bound
  intro i
  have hc : keyPositiveCount rows i≤(rows.get i).length := List.countP_le_length
  have hPow : 0<(2:ℕ)^P := by positivity
  exact max_le (by omega) (hc.trans (hRows i))

lemma keyWeightDenominator_le_pow (p : Fin n→ℚ) (Pp : ℕ) (hp : ∀ i,RationalHeight (p i) Pp) :
    keyWeightDenominator p≤2^(n*(Pp+3)) := by
  apply nat_prod_pow_bound
  intro i
  have h := rationalHeight_one.add (rationalHeight_four.mul (hp i))
  exact (h.mono (by omega : 0+(2+Pp)+1≤Pp+3)).1

/-- An explicit bit-length bound on the single product denominator. -/
theorem keyCommonDenominator_le_pow (rows : Vector (List ℚ) n) (p : Fin n→ℚ)
    (m Y P Pp U Z b R : ℕ) (hRows : ∀ i,(rows.get i).length≤m) (hm : m≤2^P)
    (hY : ∀ i q,q∈rows.get i → RationalHeight q Y) (hp : ∀ i,RationalHeight (p i) Pp)
    (u z : ℚ) (hu : RationalHeight u U) (hz : RationalHeight z Z) :
    keyCommonDenominator rows p u z b R≤2^keyDenominatorHeight n m Y P Pp U Z b R := by
  have hObs := keyObservationDenominator_le_pow rows m Y hRows hY
  have hCount := keyPositiveDenominator_le_pow rows P (fun i => (hRows i).trans hm)
  have hWeight := keyWeightDenominator_le_pow p Pp hp
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hObs hWeight)
    (Nat.mul_le_mul (by decide : 24≤2^5) hCount))
    (Nat.mul_le_mul (Nat.mul_le_mul hz.2 hu.2) (le_refl ((2:ℕ)^(R*b))))
  change keyCommonDenominator rows p u z b R≤_ at h
  apply h.trans_eq
  simp only [←pow_add]
  congr 1
  unfold keyDenominatorHeight
  omega

lemma key_weight_ge_one (p : Fin n→ℚ) (hp : ∀ i,0≤p i) (l : List (Fin n)) :
    1≤(countedPlannerWeight p l).1 := by
  induction l with
  | nil => norm_num [countedPlannerWeight]
  | cons i l ih =>
    change 1≤(1+4*p i)*(countedPlannerWeight p l).1
    exact (le_mul_of_one_le_left (by linarith only [ih]) (by linarith only [hp i])).trans' ih

private lemma frame_wait_bounds (p : Fin n→ℚ) (x : ScalarPlannerListState n ℚ) :
    0≤(countedScalarPlannerFrame p x).1.emptyValue ∧ (countedScalarPlannerFrame p x).1.emptyValue≤4 := by
  let u := max 0 (min 1 x.2.1)
  let z := max 0 (min 4 x.2.2)
  have hu0 : 0≤u := le_max_left _ _
  have hu1 : u≤1 := max_le (by norm_num) (min_le_left _ _)
  have hz0 : 0≤z := le_max_left _ _
  have hz4 : z≤4 := max_le (by norm_num) (min_le_left _ _)
  exact ⟨mul_nonneg hz0 hu0,(mul_le_of_le_one_right hz0 hu1).trans hz4⟩

/-- The absolute bound is for the actual rational key recursion and every
seed, not only for its expected value. -/
theorem countedScalarKeyEstimate_abs_le {k : Fin n→ℕ}
    (y : (i : Fin n)→Fin (k i)→ℚ) (p : Fin n→ℚ) (hp : ∀ i,0≤p i)
    (hcap : ∀ i j,y i j≤1) (r : ℕ) (x : ScalarPlannerListState n ℚ)
    (t : SixSampleTree ((Fin n→ℚ)×(Fin n→ℚ)) r) :
    |((countedScalarKeyRecursion (plannerStoredRows y) p).sixEstimate r x t).1|≤4+(r:ℚ)/4 := by
  rw [CountedPlannerRecursion.sixEstimate_value]
  apply sixSampleEstimate_abs_le
  · intro q _
    change |(countedScalarPlannerFrame p q).1.emptyValue|≤4
    rw [abs_of_nonneg (frame_wait_bounds p q).1]
    exact (frame_wait_bounds p q).2
  · intro q
    have hβ := key_weight_ge_one p hp (countedScalarPlannerFrame p q).1.active
    have hβ0 : 0<(countedScalarPlannerFrame p q).1.weight := zero_lt_one.trans_le hβ
    change |(countedScalarPlannerFrame p q).1.emptyValue/(countedScalarPlannerFrame p q).1.weight|≤4
    rw [abs_div,abs_of_pos hβ0]
    exact (div_le_self (abs_nonneg _) hβ).trans (by
      rw [abs_of_nonneg (frame_wait_bounds p q).1]
      exact (frame_wait_bounds p q).2)
  · intro q o a
    cases hi : o.1 with
    | none => simp [countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,countedScalarPlannerPayoff,hi]
    | some i =>
      let l := (countedPlannerActive p o.2.2).1
      let β := (countedPlannerWeight p l).1
      have hβ : 1≤β := key_weight_ge_one p hp l
      have hβ0 : 0<β := zero_lt_one.trans_le hβ
      have h0 := empiricalConditionalExcess_nonnegative (y i) (β*max 0 a)
      have h1 := empiricalConditionalExcess_le_one (y i) (hcap i) (v:=β*max 0 a) (mul_nonneg hβ0.le (le_max_left 0 a))
      change 0≤(countedScalarPlannerPayoff (plannerStoredRows y) p o (max 0 a)).1 ∧
        (countedScalarPlannerPayoff (plannerStoredRows y) p o (max 0 a)).1≤1
      simp only [countedScalarPlannerPayoff,hi,plannerStoredRows_get,countedPlannerExcess_ofFn]
      exact ⟨div_nonneg h0 hβ0.le,(div_le_one hβ0).mpr (h1.trans hβ)⟩

/-- Polynomial-in-depth height of a weighted output at the actual finite
fair-word seed. All factors of the common denominator are explicit. -/
theorem countedScalarKeyEstimate_polynomialDepthHeight {k : Fin n→ℕ}
    (y : (i : Fin n)→Fin (k i)→ℚ) (m Y P U Z b R : ℕ)
    (hk : ∀ i,k i≤m) (hm : m≤2^P) (hY : ∀ i j,RationalHeight (y i j) Y)
    (hcap : ∀ i j,y i j≤1) (x : ScalarPlannerListState n ℚ) (hx : x.1.Nodup)
    (hu : RationalHeight x.2.1 U) (hz : RationalHeight x.2.2 Z)
    (t : SixSampleTree (IndependentKeyFairSeed n b) R) :
    RationalHeight
      ((countedScalarKeyRecursion (plannerStoredRows y) (keyEmpiricalProbabilities y)).sixEstimate R x
        (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) R t)).1
      ((R+1)*keyDenominatorHeight n m Y P (2*P) U Z b R+R+3) := by
  let rows := plannerStoredRows y
  let p := keyEmpiricalProbabilities y
  let D := keyCommonDenominator rows p x.2.1 x.2.2 b R
  let H := keyDenominatorHeight n m Y P (2*P) U Z b R
  let v := ((countedScalarKeyRecursion rows p).sixEstimate R x
    (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) R t)).1
  have hDen := countedScalarKeyEstimate_commonDenominator y b R x hx t
  have hp : ∀ i,RationalHeight (p i) (2*P) := by
    intro i
    have he : p i=(countedPlannerRowProbability (List.ofFn (y i))).1 :=
      (countedPlannerProbabilities_ofFn y i).trans (countedPlannerRowProbability_ofFn (y i)).symm
    rw [he]
    exact countedPlannerRowProbability_height _ P (by rw [List.length_ofFn]; exact (hk i).trans hm)
  have hRows : ∀ i,(rows.get i).length≤m := by intro i; simpa only [rows,plannerStoredRows_get,List.length_ofFn] using hk i
  have hData : ∀ i q,q∈rows.get i → RationalHeight q Y := by
    intro i q hq
    rw [plannerStoredRows_get] at hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    exact hY i j
  have hD := keyCommonDenominator_le_pow rows p m Y P (2*P) U Z b R hRows hm hData hp _ _ hu hz
  have hDPos : 0<D := hDen.1
  have hDPow : D^(R+1)≤2^((R+1)*H) := by
    have h : D^(R+1)≤(2^H)^(R+1) := Nat.pow_le_pow_left hD (R+1)
    exact h.trans_eq (by rw [←pow_mul]; congr 1; ring)
  have hden : v.den≤2^((R+1)*H) :=
    (Nat.le_of_dvd (by positivity : 0<D^(R+1)) hDen.2).trans hDPow
  have hAbs := countedScalarKeyEstimate_abs_le y p (keyEmpiricalProbabilities_nonnegative y) hcap R x
    (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) R t)
  have hValue : |v|≤(R+4:ℕ) := by
    have hR : (0:ℚ)≤R := Nat.cast_nonneg _
    push_cast
    linarith only [hAbs,hR]
  have hNum : R+4≤2^(R+3) := by simpa only [Nat.add_assoc] using Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=R+3))
  simpa only [Nat.add_assoc] using rationalHeight_of_denominator_abs (q:=v) (D:=(R+1)*H) (A:=R+4) (B:=R+3) hden hValue hNum

end ProphetSecretary.Statistics
