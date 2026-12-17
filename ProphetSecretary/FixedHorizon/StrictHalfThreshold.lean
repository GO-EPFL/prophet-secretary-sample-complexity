import ProphetSecretary.FixedHorizon.StrictHalfDuration
import ProphetSecretary.Model.TopRankSet

/-! # Threshold revenue when the expected number of qualifiers is fixed -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.StrictHalf
open Model
variable {n : ℕ}

/-- The expected amount paid by a fixed threshold includes all excesses
weighted by the exact reach probabilities. -/
lemma threshold_identity (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (t : ℝ) :
    let π := RandomizedPolicy.constantThreshold t n
    π.expectedReward P = t * (1 - P.valuesLaw.real {x | ∀ i, x i < t}) +
      ∑ i, P.excessMean t i * π.rule.reachProbability P π.seedLaw i := by
  let π := RandomizedPolicy.constantThreshold t n
  haveI : Subsingleton π.Seed := by change Subsingleton Unit; infer_instance
  let μ := P.worldLaw π.seedLaw
  let N : Set π.World := {ω | ∀ i, ω.1 i < t}
  let I : Fin n → π.World → ℝ := fun i ω => if π.rule.Reaches ω.2.2 ω.1 ω.2.1 i then 1 else 0
  let F : Fin n → π.World → ℝ := fun i ω => max (ω.1 i - t) 0
  have hN : MeasurableSet {x : Fin n → ℝ | ∀ i, x i < t} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  have hNm : MeasurableSet N := hN.preimage measurable_fst
  have hfst : MeasurePreserving (fun ω : π.World => ω.1) μ P.valuesLaw := measurePreserving_fst
  have hprob : μ.real N = P.valuesLaw.real {x | ∀ i, x i < t} :=
    congrArg ENNReal.toReal (hfst.measure_preimage hN.nullMeasurableSet)
  have hIi (i : Fin n) : Measurable (I i) := Measurable.ite
    (π.rule.measurableSet_reaches π.measurable_rule (measurable_snd.comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp measurable_fst)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) i)
    measurable_const measurable_const
  have hprod (i : Fin n) : Integrable (fun ω => F i ω * I i ω) μ := by
    have hv : MeasurePreserving (fun ω : π.World => ω.1 i) μ (P.law i) :=
      (measurePreserving_eval P.law i).comp measurePreserving_fst
    have hFI : Integrable (F i) μ := hv.integrable_comp_of_integrable
      ((P.integrable_maximum_iff.mp hP i).sub (integrable_const t)).pos_part
    have hFm : Measurable (F i) := (hv.measurable.sub_const t).max measurable_const
    apply hFI.mono' (hFm.mul (hIi i)).aestronglyMeasurable
    filter_upwards with ω
    dsimp [I, F]
    split_ifs <;> simp [abs_of_nonneg (le_max_right (ω.1 i - t) 0)]
  have hreward : π.realizedReward =ᵐ[μ] fun ω =>
      Nᶜ.indicator (fun _ => t) ω + ∑ i, F i ω * I i ω := by
    filter_upwards [P.world_clocks_mem_unitInterval π.seedLaw,
      P.world_clocks_distinct π.seedLaw] with ω hω hinj
    change (constantThresholdRule t n).reward ω.2.2 Finset.univ ω.1 ω.2.1 = _
    have hu : ω.2.2 = () := Subsingleton.elim _ _
    rw [hu, constantThresholdRule_reward_decomposition t ω.1 ω.2.1 (fun i => (hω i).2) hinj]
    have hqual : (∃ i, t ≤ ω.1 i) ↔ ω ∈ Nᶜ := by
      simp only [N, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt]
    simp only [hqual, I, F, hu, π, RandomizedPolicy.constantThreshold, Set.indicator_apply]
    simp
    exact congrArg (fun d : Decidable (ω ∈ Nᶜ) => @ite ℝ (ω ∈ Nᶜ) d t 0)
      (Subsingleton.elim _ _)
  have hsum : Integrable (fun ω : π.World => ∑ i, F i ω * I i ω) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hprod i)
  change (∫ ω, π.realizedReward ω ∂μ) = _
  rw [integral_congr_ae hreward,
    integral_add ((integrable_const t).indicator hNm.compl) hsum, integral_indicator_const t hNm.compl,
    smul_eq_mul, measureReal_compl hNm, probReal_univ, hprob, mul_comm _ t,
    integral_finsetSum Finset.univ (fun i _ => hprod i)]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => constantThreshold_excess_reach_integral P hP t i)

lemma sparse_threshold_bound (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {t : ℝ} (htail : (∑ i, (P.law i).real (Ici t)) ≤ 9/10) :
    t * (1 - P.valuesLaw.real {x | ∀ i, x i < t}) +
      (11/20) * (∑ i, P.excessMean t i) ≤ optimalScalarValue P 1 0 := by
  let π := RandomizedPolicy.constantThreshold t n
  have h := scalarObjective_le_optimal π P hP zero_le_one le_rfl
  rw [π.scalarObjective_eq P hP,one_mul,zero_mul,add_zero] at h
  apply le_trans _ h
  have hid := threshold_identity P hP t
  change π.expectedReward P = _ at hid
  rw [hid,Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (sparse_reach P t htail i) (P.excessMean_nonnegative t i)

lemma activation_lower (P : Instance n) {t : ℝ}
    (he : (∑ i, (P.law i).real (Ici t)) = 9/10) :
    51/100 ≤ 1 - P.valuesLaw.real {x | ∀ i, x i < t} := by
  have h := P.noEligible_probability_le_exp (fun _ => Ici t) (fun _ => measurableSet_Ici)
  simp only [Set.mem_Ici, not_le] at h
  rw [he, Real.exp_neg] at h
  have hl : (29:ℝ)/20 ≤ Real.exp (9/20) := by linarith only [Real.add_one_le_exp (9/20)]
  have he2 : (29/20:ℝ)^2 ≤ Real.exp (9/10) := by
    rw [show (9:ℝ)/10 = 9/20 + 9/20 by norm_num, Real.exp_add, sq]
    exact mul_self_le_mul_self (by norm_num) hl
  have hsmall : (Real.exp (9/10))⁻¹ ≤ (49:ℝ)/100 := by
    rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [he2]
  linarith only [h,hsmall]

end ProphetSecretary.FixedHorizon.StrictHalf
