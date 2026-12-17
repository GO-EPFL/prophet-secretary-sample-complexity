import ProphetSecretary.Statistics.ScalarKeyRationalHeight
import ProphetSecretary.Analysis.SixSampleDenominator
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Common denominators of the empirical independent-key recursion

The coefficient denominator contains each observed denominator, each positive
row count, and the numerator of each factor `1+4p_i`. The correction weight
24 is included before the piecewise affine payoff is expanded.
-/

open scoped BigOperators
namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n : ℕ}

def keyObservationDenominator (rows : Vector (List ℚ) n) : ℕ :=
  ∏ i : Fin n,((rows.get i).map Rat.den).prod

def keyPositiveCount (rows : Vector (List ℚ) n) (i : Fin n) : ℕ :=
  (rows.get i).countP (fun q => decide (0<q))

def keyPositiveDenominator (rows : Vector (List ℚ) n) : ℕ :=
  ∏ i : Fin n,max 1 (keyPositiveCount rows i)

def keyWeightDenominator (p : Fin n→ℚ) : ℕ :=∏ i : Fin n,(1+4*p i).num.natAbs

def keyCoefficientDenominator (rows : Vector (List ℚ) n) (p : Fin n→ℚ) : ℕ :=
  keyObservationDenominator rows*keyWeightDenominator p*(24*keyPositiveDenominator rows)

def keyCommonDenominator (rows : Vector (List ℚ) n) (p : Fin n→ℚ) (u z : ℚ) (b R : ℕ) : ℕ :=
  keyCoefficientDenominator rows p*(z.den*u.den*2^(R*b))

lemma keyObservationDenominator_pos (rows : Vector (List ℚ) n) : 0<keyObservationDenominator rows := by
  have hRow (l : List ℚ) : 0<(l.map Rat.den).prod := by
    induction l with
    | nil => simp
    | cons a l ih => simpa only [List.map_cons,List.prod_cons] using Nat.mul_pos a.pos ih
  exact Finset.prod_pos (fun i _ => hRow (rows.get i))

lemma keyPositiveDenominator_pos (rows : Vector (List ℚ) n) : 0<keyPositiveDenominator rows :=
  Finset.prod_pos (fun _ _ => by omega)

lemma keyWeightDenominator_pos (p : Fin n→ℚ) (hp : ∀ i,0≤p i) : 0<keyWeightDenominator p := by
  apply Finset.prod_pos
  intro i _
  apply Int.natAbs_pos.mpr
  apply Rat.num_ne_zero.mpr
  have h : 0<1+4*p i := by linarith only [hp i]
  exact h.ne'

lemma keyCommonDenominator_pos (rows : Vector (List ℚ) n) (p : Fin n→ℚ) (hp : ∀ i,0≤p i)
    (u z : ℚ) (b R : ℕ) : 0<keyCommonDenominator rows p u z b R := by
  unfold keyCommonDenominator keyCoefficientDenominator
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (keyObservationDenominator_pos rows) (keyWeightDenominator_pos p hp))
    (Nat.mul_pos (by decide) (keyPositiveDenominator_pos rows)))
    (Nat.mul_pos (Nat.mul_pos z.pos u.pos) (by positivity))

lemma key_observation_den_dvd (rows : Vector (List ℚ) n) (i : Fin n) (q : ℚ) (hq : q∈rows.get i) :
    q.den∣keyObservationDenominator rows :=
  (List.dvd_prod (List.mem_map.mpr ⟨q,hq,rfl⟩)).trans
    (Finset.dvd_prod_of_mem (fun i : Fin n => ((rows.get i).map Rat.den).prod) (Finset.mem_univ i))

lemma key_positiveCount_dvd (rows : Vector (List ℚ) n) (i : Fin n) (hci : 0<keyPositiveCount rows i) :
    keyPositiveCount rows i∣keyPositiveDenominator rows := by
  have h := Finset.dvd_prod_of_mem (fun i : Fin n => max 1 (keyPositiveCount rows i)) (Finset.mem_univ i)
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  unfold keyPositiveDenominator
  simpa only [max_eq_right (show 1≤keyPositiveCount rows i by omega)] using hd

lemma key_weight_inv_den_dvd (p : Fin n→ℚ) (l : List (Fin n)) (hl : l.Nodup) :
    DenominatorDivides ((countedPlannerWeight p l).1)⁻¹ (keyWeightDenominator p) := by
  rw [countedPlannerWeight_toFinset p l hl,←Finset.prod_inv_distrib]
  exact (denominatorDivides_prod l.toFinset (fun i => (1+4*p i)⁻¹)
    (fun i => (1+4*p i).num.natAbs) (fun i _ => denominatorDivides_inv _)).mono
      (Finset.prod_dvd_prod_of_subset _ Finset.univ _ (Finset.subset_univ _))

lemma key_weight_pos (p : Fin n→ℚ) (hp : ∀ i,0≤p i) (l : List (Fin n)) :
    0<(countedPlannerWeight p l).1 := by
  induction l with
  | nil => norm_num [countedPlannerWeight]
  | cons i l ih =>
    change 0<(1+4*p i)*(countedPlannerWeight p l).1
    exact mul_pos (by linarith only [hp i]) ih

lemma keyCoefficientDenominator_dvd_common (rows : Vector (List ℚ) n) (p : Fin n→ℚ)
    (u z : ℚ) (b R : ℕ) : keyCoefficientDenominator rows p∣keyCommonDenominator rows p u z b R :=
  ⟨z.den*u.den*2^(R*b),rfl⟩

lemma key_affine_constant_den (rows : Vector (List ℚ) n) (p : Fin n→ℚ)
    (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) (q : ℚ) (hq : q∈rows.get i)
    (hci : 0<keyPositiveCount rows i) :
    DenominatorDivides (q/(24*(keyPositiveCount rows i:ℚ)*(countedPlannerWeight p l).1))
      (keyCoefficientDenominator rows p) := by
  have hq' : DenominatorDivides q q.den := dvd_rfl
  have hβ := key_weight_inv_den_dvd p l hl
  have hc := denominatorDivides_inv_nat (24*keyPositiveCount rows i)
  have h := (hq'.mul hβ).mul hc
  have he : q*((countedPlannerWeight p l).1)⁻¹*((24*keyPositiveCount rows i:ℕ):ℚ)⁻¹=
      q/(24*(keyPositiveCount rows i:ℚ)*(countedPlannerWeight p l).1) := by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he] at h
  exact h.mono (Nat.mul_dvd_mul (Nat.mul_dvd_mul (key_observation_den_dvd rows i q hq) dvd_rfl)
    (Nat.mul_dvd_mul dvd_rfl (key_positiveCount_dvd rows i hci)))

lemma key_affine_coefficient_den (rows : Vector (List ℚ) n) (p : Fin n→ℚ) (i : Fin n)
    (hci : 0<keyPositiveCount rows i) :
    DenominatorDivides (1/(24*(keyPositiveCount rows i:ℚ))) (keyCoefficientDenominator rows p) := by
  have hc := denominatorDivides_inv_nat (24*keyPositiveCount rows i)
  have hFactor : 24*keyPositiveCount rows i∣24*keyPositiveDenominator rows :=
    Nat.mul_dvd_mul dvd_rfl (key_positiveCount_dvd rows i hci)
  have hRest : 24*keyPositiveDenominator rows∣keyCoefficientDenominator rows p :=
    ⟨keyObservationDenominator rows*keyWeightDenominator p,by unfold keyCoefficientDenominator; ring⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat,one_div] using hc.mono (hFactor.trans hRest)

private lemma rationalScale_list_sum (c : ℚ) (l : List ℚ) : c*l.sum=(l.map (fun q => c*q)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.sum_cons,List.map_cons,mul_add,ih]

/-- Including the correction factor first gives one denominator increment:
constants and child coefficients share the single product denominator. -/
theorem countedScalarKeyPayoff_scaled_den (rows : Vector (List ℚ) n) (p : Fin n→ℚ)
    (hp : ∀ i,0≤p i) (o : PlannerListOutput n ℚ) (hO : o.2.2.Nodup)
    (u z : ℚ) (b R aPower : ℕ) (a : ℚ)
    (ha : DenominatorDivides a ((keyCommonDenominator rows p u z b R)^aPower)) :
    DenominatorDivides ((1/24:ℚ)*(countedScalarPlannerPayoff rows p o (max 0 a)).1)
      ((keyCommonDenominator rows p u z b R)^(aPower+1)) := by
  let D := keyCommonDenominator rows p u z b R
  let B := keyCoefficientDenominator rows p
  have hBD : B∣D := keyCoefficientDenominator_dvd_common rows p u z b R
  cases hi : o.1 with
  | none => simpa only [countedScalarPlannerPayoff,hi,mul_zero] using denominatorDivides_zero (D^(aPower+1))
  | some i =>
    let l := (countedPlannerActive p o.2.2).1
    let β := (countedPlannerWeight p l).1
    let c := keyPositiveCount rows i
    have hl : l.Nodup := countedPlannerActive_nodup p o.2.2 hO
    have hβ : 0<β := key_weight_pos p hp l
    have hPos : DenominatorDivides (max 0 a) (D^aPower) := (denominatorDivides_zero _).max ha
    unfold countedScalarPlannerPayoff
    rw [hi]
    dsimp only
    unfold countedPlannerExcess
    dsimp only
    rw [countedPlannerExcessTotals_value]
    dsimp only
    by_cases hc : c=0
    · change DenominatorDivides ((1/24:ℚ)*(((rows.get i).map _).sum/(c:ℚ)/β)) _
      simp only [hc,Nat.cast_zero,div_zero,zero_div,mul_zero]
      exact denominatorDivides_zero _
    · have hcPos : 0<c := Nat.pos_of_ne_zero hc
      let C : ℚ := 1/(24*(c:ℚ)*β)
      have hc0 : (c:ℚ)≠0 := Nat.cast_ne_zero.mpr hc
      have hβ0 : β≠0 := hβ.ne'
      have hEq : (1/24:ℚ)*(((rows.get i).map
          (fun q => if 0<q then max 0 (q-β*max 0 a) else 0)).sum/(c:ℚ)/β)=
          ((rows.get i).map (fun q => C*(if 0<q then max 0 (q-β*max 0 a) else 0))).sum := by
        have hMap : ((rows.get i).map (fun q => C*(if 0<q then max 0 (q-β*max 0 a) else 0)))=
            ((rows.get i).map (fun q => if 0<q then max 0 (q-β*max 0 a) else 0)).map (fun v => C*v) := by
          simp only [List.map_map,Function.comp_def]
        rw [hMap,←rationalScale_list_sum]
        dsimp only [C]
        field_simp
      change DenominatorDivides ((1/24:ℚ)*(((rows.get i).map
        (fun q => if 0<q then max 0 (q-β*max 0 a) else 0)).sum/(c:ℚ)/β)) _
      rw [hEq]
      apply denominatorDivides_list_sum
      intro v hv
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      by_cases hq0 : 0<q
      · rw [if_pos hq0]
        rcases max_choice 0 (q-β*max 0 a) with he | he
        · rw [he,mul_zero]
          exact denominatorDivides_zero _
        · rw [he]
          have hAffine : C*(q-β*max 0 a)=q/(24*(c:ℚ)*β)-(1/(24*(c:ℚ)))*max 0 a := by
            dsimp only [C]
            field_simp
          rw [hAffine]
          have hConst := (key_affine_constant_den rows p i l hl q hq hcPos).mono hBD
          have hCoeff := (key_affine_coefficient_den rows p i hcPos).mono hBD
          exact (hConst.lift_power aPower).sub (hCoeff.mul_power hPos)
      · rw [if_neg hq0,mul_zero]
        exact denominatorDivides_zero _

end ProphetSecretary.Statistics
