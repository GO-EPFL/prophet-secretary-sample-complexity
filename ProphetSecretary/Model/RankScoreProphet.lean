import ProphetSecretary.Model.TopRankScores
import ProphetSecretary.Model.RankShiftSelection
import ProphetSecretary.Model.RankMomentDecomposition

/-!
# Prophet response to centered eligible-value scores

The eligible part of the maximum is recovered by the negative score.
The centering cost is at most the largest individual mean. The two
remaining errors are the cutoff and the probability of missing the
upper rank segment, multiplied by the offer cap.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

lemma Instance.eligibleValue_mean_mul_cap_le (P : Instance n) {H : ℝ} (hH : 0<H)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (E : Fin n → Set ℝ) (hE : ∀ i,MeasurableSet (E i)) (i : Fin n) :
    H*(∫ x,eligibleValue H (E i) x ∂P.law i)≤∫ x,x ∂P.law i := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hI := P.integrable_maximum_iff.mp hP i
  have hY := integrable_of_range (P.law i) (measurable_eligibleValue H (hE i)) (eligibleValue_mem_unit H (E i))
  rw [← integral_const_mul]
  apply integral_mono_ae (hY.const_mul H) hI
  filter_upwards [P.nonnegative i,hcap i] with x hx hxH
  rw [eligibleValue_eq_on_support hH (E i) ⟨hx,hxH⟩]
  by_cases he : x∈E i
  · rw [if_pos he,mul_div_cancel₀ _ hH.ne']
    exact le_rfl
  · rw [if_neg he,mul_zero]
    exact hx

/-- A pathwise comparison with the full-vector prophet. The miss event
is analytical and is never supplied to an online policy. -/
lemma prophet_eligibleScore_recovery (P : Instance n) {H K b : ℝ}
    (hH : 0<H) (hK : 0≤K) (hb : 0≤b)
    (E : Fin n → Set ℝ)
    (hMean : ∀ i,H*(∫ z,eligibleValue H (E i) z ∂P.law i)≤K)
    (x : Fin n → ℝ) (hx : ∀ i,x i∈Icc (0:ℝ) H) :
    Instance.maximum x-K-b-H*(if b<Instance.maximum x ∧ x∈missedWinner E then 1 else 0)≤
      -H*prophetResponse (fun i => eligibleValueScore (P.law i) H (E i)) x := by
  by_cases hMax : 0<Instance.maximum x
  · obtain ⟨i,hi⟩ := exists_prophetWins hMax
    rw [prophetResponse_eq_of_winner _ hi]
    unfold eligibleValueScore
    rw [eligibleValue_eq_on_support hH (E i) (hx i)]
    by_cases he : x i∈E i
    · rw [if_pos he]
      have hh : H*(x i/H)=x i := mul_div_cancel₀ _ hH.ne'
      have hm := hMean i
      by_cases hmiss : b<Instance.maximum x ∧ x∈missedWinner E
      · rw [if_pos hmiss]
        nlinarith only [hm,hh,hi.2.1,hb,hH]
      · rw [if_neg hmiss]
        nlinarith only [hm,hh,hi.2.1,hb]
    · rw [if_neg he]
      have hm := hMean i
      by_cases hmb : b<Instance.maximum x
      · have hmiss : b<Instance.maximum x ∧ x∈missedWinner E := ⟨hmb,⟨i,hi,he⟩⟩
        rw [if_pos hmiss]
        have hMaxH : Instance.maximum x≤H := hi.2.1 ▸ (hx i).2
        nlinarith only [hm,hMaxH,hb]
      · rw [if_neg (fun h => hmb h.1)]
        have hmle := not_lt.mp hmb
        nlinarith only [hm,hmle]
  · have hZero := le_antisymm (not_lt.mp hMax) (Instance.maximum_nonnegative x)
    rw [prophetResponse_zero_of_maximum_zero _ hZero,hZero,mul_zero]
    split_ifs <;> nlinarith only [hK,hb,hH]

/-- The maximum-minus-largest-mean separation transfers to a quantitative
prophet score response before any online selection argument. -/
theorem Instance.expectedProphet_eligibleScore_recovery (P : Instance n) {H K b : ℝ}
    (hH : 0<H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H) (hK : 0≤K) (hb : 0≤b)
    (hMean : ∀ i,(∫ x,x ∂P.law i)≤K)
    (E : Fin n → Set ℝ) (hE : ∀ i,MeasurableSet (E i)) :
    P.expectedMaximum-K-b-H*P.valuesLaw.real {x | b<Instance.maximum x ∧ x∈missedWinner E}≤
      -H*P.expectedProphetResponse (fun i => eligibleValueScore (P.law i) H (E i)) := by
  let D : Set (Fin n → ℝ) := {x | b<Instance.maximum x ∧ x∈missedWinner E}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const Instance.measurable_maximum).inter (measurableSet_missedWinner E hE)
  have hI : Integrable (fun x : Fin n → ℝ => if x∈D then (1:ℝ) else 0) P.valuesLaw := by
    apply Integrable.of_bound (Measurable.ite hD measurable_const measurable_const).aestronglyMeasurable 1
    exact Eventually.of_forall (fun x => by split_ifs <;> norm_num)
  have hCap : ∀ᵐ x ∂P.valuesLaw,∀ i,x i≤H := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hcap i)
  have hP := P.integrable_maximum_of_bounded hcap
  have hScore := P.integrable_prophetResponse _
    (fun i => measurable_eligibleValueScore (P.law i) H (hE i))
    (fun i x => eligibleValueScore_abs_le_one (P.law i) H (hE i) x)
  have hm := integral_mono_ae (((hP.sub (integrable_const K)).sub (integrable_const b)).sub (hI.const_mul H))
    (hScore.const_mul (-H)) (by
      filter_upwards [P.ae_nonnegative,hCap] with x hx hxH
      exact prophet_eligibleScore_recovery P hH hK hb E
        (fun i => (P.eligibleValue_mean_mul_cap_le hH hcap E hE i).trans (hMean i)) x
        (fun i => ⟨hx i,hxH i⟩))
  change (∫ x,Instance.maximum x-K-b-H*(if x∈D then (1:ℝ) else 0) ∂P.valuesLaw)≤
    ∫ x,-H*prophetResponse (fun i => eligibleValueScore (P.law i) H (E i)) x ∂P.valuesLaw at hm
  have hSub : Integrable (fun x => Instance.maximum x-K) P.valuesLaw := hP.sub (integrable_const K)
  have hSub2 : Integrable (fun x => Instance.maximum x-K-b) P.valuesLaw := hSub.sub (integrable_const b)
  rw [integral_sub hSub2 (hI.const_mul H),
    integral_sub hSub (integrable_const b),
    integral_sub hP (integrable_const K),integral_const,integral_const,
    probReal_univ,one_smul,one_smul,integral_const_mul,integral_const_mul] at hm
  have hInd : (∫ x : Fin n → ℝ,if x∈D then (1:ℝ) else 0 ∂P.valuesLaw)=P.valuesLaw.real D := by
    simpa only [Set.indicator_apply,Pi.one_apply] using integral_indicator_one (μ := P.valuesLaw) hD
  rw [hInd] at hm
  exact hm

end ProphetSecretary.Model
