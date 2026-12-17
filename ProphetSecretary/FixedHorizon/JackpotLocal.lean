import ProphetSecretary.FixedHorizon.JackpotRefresh
import ProphetSecretary.FixedHorizon.JackpotNearIntegral
import ProphetSecretary.Model.BellmanPerformance

/-! # A causal policy's pathwise near and far costs after refreshing clocks -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

noncomputable def nearCharge (ρ z x v t : ℝ) (ω : Fin N → ℝ) : ℝ :=
  if 1-t ≤ 2*x/z then max 0 (|empiricalCDF ω t-t| - ρ*|x-v|) else 0

noncomputable def badTime (d t : ℝ) (ω : Fin N → ℝ) : ℝ :=
  if 1 - empiricalCDF ω t ≤ (1-2*d)*(1-t) then 1-t else 0

lemma badTime_bound {d t : ℝ} {ω : Fin N → ℝ} (ht : t ≤ 1) :
    0 ≤ badTime d t ω := by
  unfold badTime
  split <;> linarith

lemma nearCharge_nonneg (ρ z x v t : ℝ) (ω : Fin N → ℝ) :
    0 ≤ nearCharge ρ z x v t ω := by
  unfold nearCharge
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma local_action_bound {ρ z d x v t T : ℝ} (ω : Fin N → ℝ)
    (ht : t < 1) (hz : 0 < z) (hρ : 0 < ρ) (hd : 4*d ≤ ρ*z)
    (hT : T ∈ Icc (0:ℝ) 1) (hv : z*(1-t) ≤ v)
    (a : Bool) :
    ((if a then (1:ℝ) else 0) - (if v ≤ x then 1 else 0)) *
      (T * (empiricalCDF ω t - t)) -
      ρ * (max x v - if a then x else v) ≤
    nearCharge ρ z x v t ω + (if a then badTime d t ω else 0) := by
  let E := empiricalCDF ω t - t
  have hbound : T*E ≤ |E| :=
    (le_abs_self _).trans (by
      rw [abs_mul,abs_of_nonneg hT.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hT.2)
  have hbound' : -(T*E) ≤ |E| :=
    (neg_le_abs _).trans (by
      rw [abs_mul,abs_of_nonneg hT.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hT.2)
  have hbad := badTime_bound (d := d) (t := t) (ω := ω) ht.le
  have hn := nearCharge_nonneg ρ z x v t ω
  cases a
  · by_cases h : v ≤ x
    · have hnear : 1-t ≤ 2*x/z := (le_div_iff₀ hz).mpr (by
        nlinarith only [hv,h,mul_nonneg hz.le (sub_nonneg.mpr ht.le)])
      simp only [nearCharge, if_pos hnear, if_pos h, Bool.false_eq_true, if_false,
        max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      apply le_trans _ (le_of_eq (add_zero _).symm)
      apply le_trans _ (le_max_right _ _)
      unfold E at hbound'
      linarith only [hbound']
    · simp only [h,Bool.false_eq_true,if_false,max_eq_right (le_of_not_ge h)]
      linarith only [hn]
  · by_cases h : v ≤ x
    · simp only [h,if_true,max_eq_left h]
      linarith only [hn,hbad]
    · have hxv := le_of_not_ge h
      simp only [h,if_false,if_true,max_eq_right hxv]
      by_cases hnear : 1-t ≤ 2*x/z
      · have hmajor : |E| - ρ*(v-x) ≤ nearCharge ρ z x v t ω := by
          unfold nearCharge
          rw [if_pos hnear,abs_of_nonpos (sub_nonpos.mpr hxv),neg_sub]
          exact le_max_right _ _
        unfold E at hbound hmajor
        linarith only [hbound,hmajor,hbad]
      · have hfar := (div_lt_iff₀ hz).mp (lt_of_not_ge hnear)
        have hgap : (ρ*z)*(1-t) / 2 ≤ ρ*(v-x) := by
          nlinarith only [mul_le_mul_of_nonneg_left hv hρ.le,
            mul_le_mul_of_nonneg_left hfar.le hρ.le]
        unfold badTime
        split
        · have h1 := empiricalCDF_le_one (N := N)
          have hsup : empiricalCDF ω t ≤ 1 := by
            by_cases hN : 0 < N
            · exact h1 hN ω t
            · have hN' : N = 0 := Nat.eq_zero_of_not_pos hN
              simp [empiricalCDF,hN']
          have hte : T*E ≤ 1-t := by
            unfold E
            exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hsup t) hT.1).trans
              (mul_le_of_le_one_left (sub_nonneg.mpr ht.le) hT.2)
          unfold E at hte
          nlinarith only [hte,hn,mul_nonneg hρ.le (sub_nonneg.mpr hxv)]
        · rename_i hgood
          have hte : T*E ≤ ρ*(v-x) := by
            have he : E ≤ ρ*(v-x) := by
              unfold E
              nlinarith only [hgap,lt_of_not_ge hgood,
                mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr ht.le)]
            exact (mul_le_mul_of_nonneg_left he hT.1).trans
              (mul_le_of_le_one_left (mul_nonneg hρ.le (sub_nonneg.mpr hxv)) hT.2)
          unfold E at hte
          linarith only [hte,hn]

lemma actual_continuation_eq (P : Instance n) (z : ℝ) (x u : Fin n → ℝ) (i : Fin n) :
    P.continuationAtArrival 1 z x u i = outsideContinuation P z i u (u i) := by
  have h := unseen_replaceClock_erase x u i (u i)
  rw [Function.update_eq_self] at h
  rw [Instance.continuationAtArrival,h,outsideContinuation]

lemma actual_optimal_action_eq (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z : ℝ} (hz : 0 < z) (x u : Fin n → ℝ) (i : Fin n) :
    ((P.valuePolicy hP zero_le_one hz.le).rule.action () Finset.univ x u i = true) ↔
      P.continuationAtArrival 1 z x u i ≤ x i := by
  rw [P.continuationAtArrival_eq_threshold zero_lt_one,one_mul]
  simp only [Instance.valuePolicy,Policy.action,thresholdPolicy,decide_eq_true_eq]

end ProphetSecretary.FixedHorizon
