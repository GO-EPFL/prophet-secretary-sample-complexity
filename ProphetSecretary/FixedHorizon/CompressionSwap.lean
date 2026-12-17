import ProphetSecretary.FixedHorizon.CompressionPremium
import ProphetSecretary.Model.Arrival

/-!
A zero-marginal slot contributes no information to the Bellman continuation.
Two such slots can be exchanged without changing the expected outside
premium of any extra marginal put into one slot.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace ProphetSecretary.FixedHorizon
open Model

variable {n : ℕ}

lemma designThreshold_eq_outside (Q : Instance n) (z : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    designThreshold Q z u i = outsideContinuation Q z i u (u i) := by
  have he := continuationAtArrival_update Q i (fun _ => 0) u (u i) z
  rw [Function.update_eq_self] at he
  exact he

lemma designThreshold_swap (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 < z) {i j : Fin n} (hi : Q.law i = Measure.dirac 0)
    (hj : Q.law j = Measure.dirac 0) (u : Fin n → ℝ) (k : Fin n) :
    designThreshold Q z (fun a => u (Equiv.swap i j a)) k =
      designThreshold Q z u (Equiv.swap i j k) := by
  let e := Equiv.swap i j
  let v := fun a => u (e a)
  let D := (Finset.univ.erase i).erase j
  have hD : ∀ a ∉ D, Q.law a = Measure.dirac 0 := by
    intro a ha
    by_cases hai : a = i
    · exact hai ▸ hi
    by_cases haj : a = j
    · exact haj ▸ hj
    exact (ha (by simp [D, hai, haj])).elim
  have hfi (a : Fin n) (ha : a ∈ D) : e a = a :=
    Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      (Finset.mem_erase.mp ha).1
  have he : otherUnseen v k (v k) ∩ D = otherUnseen u (e k) (v k) ∩ D := by
    ext a
    by_cases ha : a ∈ D
    · have ha' : a = e k ↔ a = k := by
        calc
          a = e k ↔ e a = e k := by rw [hfi a ha]
          _ ↔ a = k := e.injective.eq_iff
      simp only [Finset.mem_inter, ha, and_true, otherUnseen, Finset.mem_filter, Finset.mem_erase,
        ne_eq, ha', show v a = u a by rw [show v a = u (e a) from rfl, hfi a ha]]
    · simp [ha]
  have hr (A : Finset (Fin n)) := Q.optimalScalarValue_restrictTo_inter_of_zero A D hQ hD
    zero_le_one (mul_nonneg hz.le (le_max_left 0 (1-v k)))
  rw [designThreshold_eq_outside, designThreshold_eq_outside]
  exact (hr _).trans ((congrArg (fun B => optimalScalarValue (Q.restrictTo B) 1
      (z * max 0 (1-v k))) he).trans (hr _).symm)

lemma designReach_swap (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 < z) {i j : Fin n} (hi : Q.law i = Measure.dirac 0)
    (hj : Q.law j = Measure.dirac 0) (u : Fin n → ℝ) (hu : ∀ k, u k ≤ 1) :
    designReach Q Q hQ z hz (fun a => u (Equiv.swap i j a)) i =
    designReach Q Q hQ z hz u j := by
  let e := Equiv.swap i j
  let v := fun a => u (e a)
  have he : e i = j := Equiv.swap_apply_left _ _
  have h1 : designReach Q Q hQ z hz v i = ∏ k, survive Q Q z v i k :=
    clock_reach_product Q Q hQ hz.le v i (hu (e i))
  have h2 : designReach Q Q hQ z hz u j = ∏ k, survive Q Q z u j k :=
    clock_reach_product Q Q hQ hz.le u j (hu j)
  have hperm (k : Fin n) : Q.law k = Q.law (e k) := by
    by_cases hki : k = i
    · rw [hki, he, hi, hj]
    by_cases hkj : k = j
    · rw [hkj, show e j = i from Equiv.swap_apply_right i j, hi, hj]
    · rw [show e k = k from Equiv.swap_apply_of_ne_of_ne hki hkj]
  apply h1.trans
  apply Eq.trans _ h2.symm
  apply Fintype.prod_equiv e
  intro k
  have ht : designThreshold Q z v k = designThreshold Q z u (e k) :=
    designThreshold_swap Q hQ hz hi hj u k
  rw [survive, survive, ht, hperm k, show v i = u j by unfold v; rw [he]]

lemma outsidePremium_swap (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z : ℝ} (hz : 0 < z) {i j : Fin n} (hi : Q.law i = Measure.dirac 0)
    (hj : Q.law j = Measure.dirac 0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hiμ : Integrable id μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    (∫ u, outsidePremium Q hQ z hz i μ u ∂Instance.clocksLaw n) =
      ∫ u, outsidePremium Q hQ z hz j μ u ∂Instance.clocksLaw n := by
  have h := Instance.clock_reindex_measurePreserving (Equiv.swap i j)
  have he := integral_map (μ := Instance.clocksLaw n) h.measurable.aemeasurable
    (f := outsidePremium Q hQ z hz i μ)
    (by rw [h.map_eq]; exact (integrable_outsidePremium Q hQ hz i μ hiμ hnn).aestronglyMeasurable)
  rw [h.map_eq] at he
  apply he.trans
  apply integral_congr_ae
  filter_upwards [Instance.clocks_mem_unitInterval (n := n)] with u hu
  rw [outsidePremium, outsidePremium, designReach_swap Q hQ hz hi hj u (fun k => (hu k).2),
    designThreshold_swap Q hQ hz hi hj u i, Equiv.swap_apply_left]

end ProphetSecretary.FixedHorizon
