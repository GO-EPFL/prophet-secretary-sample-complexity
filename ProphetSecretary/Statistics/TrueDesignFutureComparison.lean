import ProphetSecretary.Statistics.PrefixComparison
import ProphetSecretary.Statistics.ResidualContinuationBound
import ProphetSecretary.Probability.CensoredContinuation
import Mathlib.Probability.HasLaw

/-! # True-design prefix comparison after an observed clock prefix -/
open MeasureTheory Filter
open scoped Classical BigOperators
namespace ProphetSecretary.Statistics
variable {n : ℕ}
lemma abs_futureSum_le_twice_prefixEnvelope (u ξ : Fin n → ℝ) (s : ℝ) :
    |∑ i,if s<u i then ξ i else 0|≤2*prefixEnvelope u ξ := by
  have he : (∑ i,if s<u i then ξ i else 0)=(∑ i,ξ i)-(∑ i,if u i≤s then ξ i else 0) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : u i≤s <;> simp [hi,not_lt_of_ge,lt_of_not_ge]
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (le_prefixEnvelope u ξ none)
    (abs_prefixSum_le_prefixEnvelope u ξ s)).trans_eq (by ring))
end ProphetSecretary.Statistics
namespace ProphetSecretary.Model
variable {n : ℕ}
lemma prefixEnvelope_extended_path_le (A : Finset (Fin n)) {s : ℝ} (hs : s<1)
    (H : History n) (hH : ValidPrefix A s H) (v : Fin A.card → ℝ) (hv : ∀ j,0<v j)
    (ξ : Fin n → ℝ) (η : Fin A.card → ℝ) (hξη : ∀ j,ξ (stateEmbedding A j)=η j) :
    ProphetSecretary.Statistics.prefixEnvelope v η≤2*ProphetSecretary.Statistics.prefixEnvelope (extendClocks A s H v) ξ := by
  let u := extendClocks A s H v
  have hfull : (∑ j : Fin A.card,η j)=∑ i : Fin n,if s<u i then ξ i else 0 := by
    have hdrop : (∑ i∈A,if s<u i then ξ i else 0)=∑ i : Fin n,if s<u i then ξ i else 0 := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i _ hi
      exact if_neg (not_lt_of_ge (extendClocks_past_le A H hH v i hi))
    rw [←hdrop,←sum_stateEmbedding_futureSuffix A (fun i => if s<u i then ξ i else 0)]
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (show s<u (stateEmbedding A j) from extendClocks_future_gt A hs H v j (hv j)),hξη]
  have hpart (j : Fin A.card) : ProphetSecretary.Statistics.prefixSum v η (some j)=
      ∑ i : Fin n,if s<u i ∧ u i≤u (stateEmbedding A j) then ξ i else 0 := by
    have hdrop : (∑ i∈A,if s<u i ∧ u i≤u (stateEmbedding A j) then ξ i else 0)=
        ∑ i : Fin n,if s<u i ∧ u i≤u (stateEmbedding A j) then ξ i else 0 := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i _ hi
      have hPast : u i≤s := extendClocks_past_le A H hH v i hi
      exact if_neg (fun h => not_lt_of_ge hPast h.1)
    rw [←hdrop,←sum_stateEmbedding_futureSuffix A (fun i => if s<u i ∧ u i≤u (stateEmbedding A j) then ξ i else 0)]
    unfold ProphetSecretary.Statistics.prefixSum
    apply Finset.sum_congr rfl
    intro k _
    have hf : s<u (stateEmbedding A k) := extendClocks_future_gt A hs H v k (hv k)
    have he : u (stateEmbedding A k)≤u (stateEmbedding A j) ↔ v k≤v j := by
      dsimp only [u]
      rw [extendClocks_stateEmbedding,extendClocks_stateEmbedding]
      constructor <;> intro h <;> nlinarith [sub_pos.mpr hs]
    simp only [hf,he,true_and,hξη]
  apply Finset.sup'_le
  intro j _
  cases j with
  | none =>
    change |∑ j : Fin A.card,η j|≤_
    rw [hfull]
    exact ProphetSecretary.Statistics.abs_futureSum_le_twice_prefixEnvelope u ξ s
  | some j =>
    rw [hpart]
    exact ProphetSecretary.Statistics.abs_intervalSum_le_twice_prefixEnvelope u ξ s _
      (extendClocks_future_gt A hs H v j (hv j)).le

lemma Instance.residualPrefixEnvelope_continuation_le (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (A : Finset (Fin n)) {s : ℝ} (hs : s<1)
    (H : History n) (hH : ValidPrefix A s H) {w c : ℝ} (hw : 0<w) (hc : 0≤c)
    (v : Fin A.card → ℝ) (hv : ∀ j,0<v j) :
    (Q.restrictTo A).residualPrefixEnvelope (P.restrictTo A) w (c*(1-s)) v≤
      2*Q.residualPrefixEnvelope P w c (extendClocks A s H v) := by
  apply prefixEnvelope_extended_path_le A hs H hH v hv
  intro j
  exact Q.transitionResidual_extend P hQ A hs H hH hw hc (fun _ => 0) v j (hv j)

lemma Instance.integrable_residualPrefixEnvelope_comp {Ω : Type*} [MeasurableSpace Ω]
    (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw) (hP : Integrable Instance.maximum P.valuesLaw)
    {w c : ℝ} (hw : 0<w) (hc : 0≤c) (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → Fin n → ℝ) (hf : Measurable f) :
    Integrable (fun v => Q.residualPrefixEnvelope P w c (f v)) μ := by
  apply Integrable.of_bound ((Q.measurable_residualPrefixEnvelope P hQ hP hw hc).comp hf).aestronglyMeasurable
    (w*(Q.totalFirstMoment+P.totalFirstMoment))
  exact Eventually.of_forall fun v => by
    change ‖Q.residualPrefixEnvelope P w c (f v)‖≤_
    have h0 : 0≤Q.residualPrefixEnvelope P w c (f v) := ProphetSecretary.Statistics.prefixEnvelope_nonnegative _ _
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    apply (ProphetSecretary.Statistics.prefixEnvelope_le_sum_abs _ _).trans
    calc
      _≤∑ i,w*((∫ x,x ∂Q.law i)+(∫ x,x ∂P.law i)) :=
        Finset.sum_le_sum (fun i _ => Q.abs_transitionResidual_le P hQ hP hw.le hc (f v) i)
      _=_ := by simp only [Instance.totalFirstMoment,Finset.sum_add_distrib,←Finset.mul_sum]

/-- The exact factor two comes from a difference of chronological prefixes. -/
theorem Instance.abs_continuationValue_difference_le_extendedPrefix (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hP : Integrable Instance.maximum P.valuesLaw)
    (A : Finset (Fin n)) {s : ℝ} (hs : s<1) (H : History n) (hH : ValidPrefix A s H)
    {w c : ℝ} (hw : 0<w) (hc : 0≤c) :
    |Q.continuationValue A (1-s) w c-P.continuationValue A (1-s) w c|≤
      2*∫ v : Fin n → ℝ,Q.residualPrefixEnvelope P w c (extendClocks A s H (v ∘ stateEmbedding A)) ∂Instance.clocksLaw n := by
  have hQA := Q.restrictTo_integrable_maximum A hQ
  have hPA := P.restrictTo_integrable_maximum A hP
  have hcu : 0≤c*(1-s) := mul_nonneg hc (sub_nonneg.mpr hs.le)
  have hb := (Q.restrictTo A).abs_value_difference_le_residualPrefix (P.restrictTo A) hQA hPA hw hcu
  have hp := Instance.restrictClocks_measurePreserving (stateEmbedding A)
  have hmean : (∫ v : Fin n → ℝ,(Q.restrictTo A).residualPrefixEnvelope (P.restrictTo A) w (c*(1-s))
      (v ∘ stateEmbedding A) ∂Instance.clocksLaw n)=
      ∫ v,(Q.restrictTo A).residualPrefixEnvelope (P.restrictTo A) w (c*(1-s)) v ∂Instance.clocksLaw A.card :=
    hp.hasLaw.integral_comp ((Q.restrictTo A).measurable_residualPrefixEnvelope (P.restrictTo A) hQA hPA hw hcu).aestronglyMeasurable
  have hL := hp.integrable_comp_of_integrable
    ((Q.restrictTo A).integrable_residualPrefixEnvelope (P.restrictTo A) hQA hPA hw hcu)
  have hR := Q.integrable_residualPrefixEnvelope_comp P hQ hP hw hc (Instance.clocksLaw n)
    (fun v => extendClocks A s H (v ∘ stateEmbedding A)) (by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i∈A
      · simp only [extendClocks,dif_pos hi,Function.comp_apply]; fun_prop
      · simp only [extendClocks,dif_neg hi]; exact measurable_const)
  have hineq := integral_mono_ae hL (hR.const_mul 2) (by
    filter_upwards [Instance.clocks_positive (m:=n)] with v hv
    exact Q.residualPrefixEnvelope_continuation_le P hQ A hs H hH hw hc
      (v ∘ stateEmbedding A) (fun j => hv _))
  rw [integral_const_mul] at hineq
  change (∫ v : Fin n → ℝ,(Q.restrictTo A).residualPrefixEnvelope (P.restrictTo A) w (c*(1-s))
    (v ∘ stateEmbedding A) ∂Instance.clocksLaw n)≤_ at hineq
  rw [hmean] at hineq
  exact hb.trans hineq
end ProphetSecretary.Model
namespace ProphetSecretary.Probability
variable {n : ℕ}
theorem abs_value_difference_pending_le_refreshPrefix (Q P : Model.Instance n)
    (hQ : Integrable Model.Instance.maximum Q.valuesLaw) (hP : Integrable Model.Instance.maximum P.valuesLaw)
    {t w c : ℝ} (ht : t<1) (hw : 0<w) (hc : 0≤c) (u : Fin n → ℝ) :
    |Q.continuationValue (pendingClockSet t u) (1-t) w c-P.continuationValue (pendingClockSet t u) (1-t) w c|≤
      2*∫ v,Q.residualPrefixEnvelope P w c (refreshClocks t (u,v)) ∂Model.Instance.clocksLaw n := by
  have h := Q.abs_continuationValue_difference_le_extendedPrefix P hQ hP (pendingClockSet t u) ht
    (Model.history Finset.univ (fun _ => 0) u t) (validPrefix_pendingClockSet t (fun _ => 0) u) hw hc
  simpa only [←refreshClocks_eq_extendClocks] using h
end ProphetSecretary.Probability
