import ProphetSecretary.FixedHorizon.CompressionScalarBand
import ProphetSecretary.Model.ZeroAppendContinuation
import ProphetSecretary.Model.UnreachedBellmanLoss

/-!
Local Bellman comparison with the independent new group maximum.
Raising one previously zero marginal by mean at most d can affect an
outside decision only when its new clock is pending. Uniformly over
all remaining states the continuation increases by at most d.
-/

open MeasureTheory Set
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

/-- P is obtained from Q by replacing a single zero at slot j. -/
structure AddsOne (Q P : Instance n) (j : Fin n) (d : ℝ) : Prop where
  zero : Q.law j = Measure.dirac 0
  outside : ∀ i, i ≠ j → P.law i = Q.law i
  mean : marginalMeans P j ≤ d

lemma AddsOne.nonnegative {Q P : Instance n} {j : Fin n} {d : ℝ}
    (h : AddsOne Q P j d) : 0 ≤ d :=
  (marginalMeans_nonneg P j).trans h.mean

private lemma stopLoss_zero_le (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (i : Fin n) (b : ℝ) :
    stopLoss (Measure.dirac 0) b ≤ stopLoss (P.law i) b := by
  have hPi := P.integrable_maximum_iff.mp hP i
  have h := integral_mono_ae (integrable_const (max 0 ((0:ℝ)-b)))
    (integrable_stopLoss _ hPi b) (by
      filter_upwards [P.nonnegative i] with x hx
      exact max_le_max le_rfl (show 0-b ≤ x-b by linarith only [hx]))
  simpa [stopLoss] using h

private lemma stopLoss_le_zero_add (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (i : Fin n) (b : ℝ) :
    stopLoss (P.law i) b ≤ stopLoss (Measure.dirac 0) b + marginalMeans P i := by
  have hPi := P.integrable_maximum_iff.mp hP i
  let a := max 0 ((0:ℝ)-b)
  have h := integral_mono_ae (integrable_stopLoss _ hPi b)
    ((integrable_const a).add hPi) (by
      filter_upwards [P.nonnegative i] with x hx
      change max 0 (x-b) ≤ a+x
      exact max_le (add_nonneg (le_max_left _ _) hx)
        (by unfold a; linarith only [le_max_right 0 ((0:ℝ)-b)]))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const a) hPi] at h
  simpa [stopLoss, marginalMeans, a] using h

lemma AddsOne.continuation_bounds {Q P : Instance n} {j : Fin n} {d : ℝ}
    (h : AddsOne Q P j d) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (A : Finset (Fin n)) {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) :
    Q.continuationValue A u 1 z ≤ P.continuationValue A u 1 z ∧
    P.continuationValue A u 1 z ≤ Q.continuationValue A u 1 z + if j ∈ A then d else 0 := by
  have hQA := Q.restrictTo_integrable_maximum A hQ
  have hPA := P.restrictTo_integrable_maximum A hP
  have hmono : Q.StopLossLE P := by
    intro i b
    by_cases hi : i = j
    · subst i
      rw [h.zero]
      exact stopLoss_zero_le _ hP j b
    · rw [h.outside i hi]
  refine ⟨(Q.restrictTo A).optimalScalarValue_mono_stopLoss (P.restrictTo A)
    hQA hPA (Q.stopLossLE_restrictTo P hmono A) zero_lt_one (mul_nonneg hz hu), ?_⟩
  let cost := fun i : Fin n => if j = i then d else 0
  have hc (i : Fin n) : 0 ≤ cost i := by
    unfold cost
    split
    · exact h.nonnegative
    · exact le_rfl
  have he (i : Fin n) (b : ℝ) : stopLoss (P.law i) b ≤ stopLoss (Q.law i) b + cost i := by
    by_cases hi : i = j
    · subst i
      rw [h.zero, show cost j = d from if_pos rfl]
      exact (stopLoss_le_zero_add P hP j b).trans (add_le_add le_rfl h.mean)
    · rw [h.outside i hi, show cost i = 0 from if_neg (Ne.symm hi), add_zero]
  have high := (P.restrictTo A).optimalScalarValue_le_of_stopLoss_error (Q.restrictTo A)
    hPA hQA (fun i => cost (stateEmbedding A i)) (fun i => hc _) (fun i b => he _ b)
    zero_lt_one (mul_nonneg hz hu)
  rw [one_mul, sum_stateEmbedding] at high
  simp only [cost, Finset.sum_ite_eq] at high
  exact high

lemma outsideContinuation_update_zero (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {j : Fin n}
    (hj : Q.law j = Measure.dirac 0) (i : Fin n) (u : Fin n → ℝ)
    (t v : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    outsideContinuation Q z i (Function.update u j v) t = outsideContinuation Q z i u t := by
  have he : (otherUnseen (Function.update u j v) i t).erase j = (otherUnseen u i t).erase j := by
    ext k
    by_cases hkj : k = j
    · subst k
      simp
    · simp only [otherUnseen, Finset.mem_erase, Finset.mem_filter, Function.update_of_ne hkj]
  have hr (A : Finset (Fin n)) :=
    Q.optimalScalarValue_restrictTo_erase_zero A j hQ hj zero_le_one
      (mul_nonneg hz (le_max_left 0 (1-t)))
  exact (hr _).trans ((congrArg (fun B => optimalScalarValue (Q.restrictTo B) 1
      (z * max 0 (1-t))) he).trans (hr _).symm)

lemma continuationAtArrival_update (P : Instance n) (i : Fin n)
    (x u : Fin n → ℝ) (t z : ℝ) :
    P.continuationAtArrival 1 z x (Function.update u i t) i =
      outsideContinuation P z i u t := by
  rw [Instance.continuationAtArrival, Function.update_self, unseen_replaceClock_erase]
  rfl

lemma AddsOne.local_loss {Q P : Instance n} {j : Fin n} {d : ℝ}
    (h : AddsOne Q P j d) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0 < z)
    (i : Fin n) (x u : Fin n → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    (Q.valuePolicy hQ zero_le_one hz.le).rule.arrivalBellmanLoss P 1 z () x
      (Function.update (Function.update u j v) i t) i ≤
    (mergeBand (outsideContinuation Q z i u) (x i) d).indicator
      (fun _ => if t ≤ v then d else 0) t := by
  let r := Function.update u j v
  let A := otherUnseen r i t
  let a := outsideContinuation Q z i u t
  let b := outsideContinuation P z i r t
  have he := outsideContinuation_update_zero Q hQ h.zero i u t v hz.le
  have hact : ((Q.valuePolicy hQ zero_le_one hz.le).rule.action () Finset.univ x
      (Function.update r i t) i = true) ↔ a ≤ x i := by
    have hf := Q.continuationAtArrival_eq_threshold zero_lt_one z x (Function.update r i t) i
    rw [one_mul, continuationAtArrival_update, show r = Function.update u j v from rfl, he] at hf
    change decide (_ ≤ _) = true ↔ _
    rw [decide_eq_true_eq]
    exact iff_of_eq (congrArg (fun y => y ≤ x i) hf.symm)
  have hbounds := h.continuation_bounds hQ hP A hz.le (le_max_left 0 (1-t))
  have hab : a ≤ b := he.ge.trans hbounds.1
  have hba : b ≤ a + if j ∈ A then d else 0 := by
    exact hbounds.2.trans_eq (congrArg (fun y => y + if j ∈ A then d else 0) he)
  have hgoal : max (x i) b - (if a ≤ x i then x i else b) ≤
      (mergeBand (outsideContinuation Q z i u) (x i) d).indicator
        (fun _ => if t ≤ v then d else 0) t := by
    have hzero : 0 ≤ (mergeBand (outsideContinuation Q z i u) (x i) d).indicator
        (fun _ => if t ≤ v then d else 0) t := by
      apply Set.indicator_nonneg
      intro _ _
      exact ite_nonneg h.nonnegative le_rfl
    by_cases hax : a ≤ x i
    · rw [if_pos hax]
      by_cases hxb : x i < b
      · have hjA : j ∈ A := by
          by_contra hnot
          rw [if_neg hnot, add_zero] at hba
          exact (not_lt_of_ge (hba.trans hax)) hxb
        have htv : t ≤ v := by
          have hru : t ≤ r j := (Finset.mem_filter.mp hjA).2
          simpa only [r, Function.update_self] using hru
        rw [if_pos hjA] at hba
        have hmem : t ∈ mergeBand (outsideContinuation Q z i u) (x i) d :=
          ⟨ht, by change x i - d ≤ a; linarith only [hxb, hba], hax⟩
        rw [Set.indicator_of_mem hmem, if_pos htv, max_eq_right hxb.le]
        linarith only [hba, hax]
      · rw [max_eq_left (not_lt.mp hxb), sub_self]
        exact hzero
    · rw [if_neg hax, max_eq_right ((not_le.mp hax).le.trans hab), sub_self]
      exact hzero
  unfold Policy.arrivalBellmanLoss
  change max (1*x i) (P.continuationAtArrival 1 z x (Function.update r i t) i) -
    (if (Q.valuePolicy hQ zero_le_one hz.le).rule.action () Finset.univ x
      (Function.update r i t) i = true then 1*x i else _) ≤ _
  simp only [one_mul, hact, continuationAtArrival_update]
  exact hgoal

end ProphetSecretary.FixedHorizon
