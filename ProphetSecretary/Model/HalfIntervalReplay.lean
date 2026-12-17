import ProphetSecretary.Probability.HalfIntervalSwap
import ProphetSecretary.Model.OrderedPolicyPair
import ProphetSecretary.Model.ScalarObjectiveBounds
import ProphetSecretary.Model.LawEndpointRegularity
import Mathlib.Probability.HasLaw

/-!
# Replaying the first half on the second half

Early observations are ignored. During the second half, each observed
clock is shifted back by one half before the original rule is simulated.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ} {Seed : Type*}

noncomputable def halfReplayObservation (o : Option (ℝ × ℝ)) : Option (ℝ × ℝ) :=
  o.bind (fun p => if 1/2≤p.1 then some (p.1-1/2,p.2) else none)

noncomputable def halfReplayHistory (H : History n) : History n := fun j => halfReplayObservation (H j)

noncomputable def Policy.halfReplay (π : Policy Seed n) : Policy Seed n where
  decide r t i x H := if 1/2≤t ∧ t<1 then π.decide r (t-1/2) i x (halfReplayHistory H) else false

lemma halfReplayHistory_history (x u : Fin n → ℝ) (hu : ∀ i,u i∈Ico (0:ℝ) 1)
    {t : ℝ} (ht : 1/2≤t) (ht1 : t<1) :
    halfReplayHistory (history Finset.univ x u t)=
      history Finset.univ x (fun j => halfIntervalSwap (u j)) (t-1/2) := by
  funext j
  simp only [halfReplayHistory,history,Finset.mem_univ,true_and]
  by_cases hj : u j<t
  · rw [if_pos hj]
    by_cases hhalf : 1/2≤u j
    · simp only [halfReplayObservation,Option.bind_some,if_pos hhalf]
      have hlt : u j-1/2<t-1/2 := by linarith only [hj]
      rw [halfIntervalSwap,if_neg (not_lt.mpr hhalf),if_pos hlt]
    · simp only [halfReplayObservation,Option.bind_some,if_neg hhalf]
      have hlt : u j<1/2 := lt_of_not_ge hhalf
      have hnot : ¬u j+1/2<t-1/2 := by linarith only [(hu j).1,ht1]
      rw [halfIntervalSwap,if_pos hlt,if_neg hnot]
  · rw [if_neg hj]
    simp only [halfReplayObservation,Option.bind_none]
    have hhalf : 1/2≤u j := ht.trans (le_of_not_gt hj)
    have hnot : ¬u j-1/2<t-1/2 := by linarith only [hj]
    rw [halfIntervalSwap,if_neg (not_lt.mpr hhalf),if_neg hnot]

lemma Policy.halfReplay_mem_accepted (π : Policy Seed n) (r : Seed) (x u : Fin n → ℝ)
    (hu : ∀ i,u i∈Ico (0:ℝ) 1) (i : Fin n) :
    i∈π.halfReplay.accepted r Finset.univ x u ↔ 1/2≤u i ∧
      i∈π.accepted r Finset.univ x (fun j => halfIntervalSwap (u j)) := by
  simp only [Policy.mem_accepted,Finset.mem_univ,true_and,Policy.action,Policy.halfReplay]
  by_cases ht : 1/2≤u i
  · rw [if_pos ⟨ht,(hu i).2⟩,halfReplayHistory_history x u hu ht (hu i).2,
      halfIntervalSwap,if_neg (not_lt.mpr ht)]
    simp only [ht,true_and]
  · rw [if_neg (fun h => ht h.1)]
    simp only [ht,false_and,Bool.false_eq_true]

lemma Policy.halfReplay_duration_ge (π : Policy Seed n) (r : Seed) (x u : Fin n → ℝ)
    (hu : ∀ i,u i∈Ico (0:ℝ) 1) :
    1/2≤π.halfReplay.stoppingTime r Finset.univ x u := by
  apply (π.halfReplay.le_stoppingTime_iff r Finset.univ x u _).mpr
  refine ⟨by norm_num,?_⟩
  intro i hi
  exact ((π.halfReplay_mem_accepted r x u hu i).mp hi).1

lemma Policy.halfReplay_selects_of_early (π : Policy Seed n) (r : Seed) (x u : Fin n → ℝ)
    (hu : ∀ i,u i∈Ico (0:ℝ) 1) (i : Fin n)
    (hi : π.Selects r Finset.univ x (fun j => halfIntervalSwap (u j)) i)
    (hearly : halfIntervalSwap (u i)<1/2) :
    π.halfReplay.Selects r Finset.univ x u i := by
  have hhalf : 1/2≤u i := by
    by_contra h
    have ht : u i<1/2 := lt_of_not_ge h
    rw [halfIntervalSwap,if_pos ht] at hearly
    linarith only [hearly,(hu i).1]
  have hmem : i∈π.halfReplay.accepted r Finset.univ x u :=
    (π.halfReplay_mem_accepted r x u hu i).mpr ⟨hhalf,hi.1⟩
  refine ⟨hmem,le_antisymm ?_ (π.halfReplay.stoppingTime_le_of_accepted r Finset.univ x u i hmem)⟩
  apply (π.halfReplay.le_stoppingTime_iff r Finset.univ x u _).mpr
  refine ⟨(hu i).2.le,?_⟩
  intro j hj
  obtain ⟨hjhalf,hjmem⟩ := (π.halfReplay_mem_accepted r x u hu j).mp hj
  have hle := π.stoppingTime_le_of_accepted r Finset.univ x (fun j => halfIntervalSwap (u j)) j hjmem
  rw [← hi.2] at hle
  change halfIntervalSwap (u i)≤halfIntervalSwap (u j) at hle
  rw [halfIntervalSwap,if_neg (not_lt.mpr hhalf),halfIntervalSwap,
    if_neg (not_lt.mpr hjhalf)] at hle
  linarith only [hle]

lemma Policy.halfReplay_reward_comparison (π : Policy Seed n) (r : Seed) (x u : Fin n → ℝ)
    (hu : ∀ i,u i∈Ico (0:ℝ) 1) (hDistinct : Function.Injective u)
    {H : ℝ} (hH : 0≤H) (hx : ∀ i,x i∈Icc (0:ℝ) H) :
    π.reward r Finset.univ x (fun j => halfIntervalSwap (u j))≤
      π.halfReplay.reward r Finset.univ x u+
        2*H*π.stoppingTime r Finset.univ x (fun j => halfIntervalSwap (u j)) := by
  let v := fun j => halfIntervalSwap (u j)
  have hvD : Function.Injective v := by
    intro i j he
    apply hDistinct
    have h := congrArg halfIntervalSwap he
    simpa only [v,halfIntervalSwap_involutive (hu i),halfIntervalSwap_involutive (hu j)] using h
  have hv0 : ∀ i,0≤v i := fun i => (halfIntervalSwap_mem (hu i)).1
  have hT0 := π.stoppingTime_nonneg r Finset.univ x v hv0
  have hR0 := π.halfReplay.reward_nonnegative r Finset.univ x u (fun i => (hx i).1)
  by_cases hEarly : π.stoppingTime r Finset.univ x v<1/2
  · rcases π.stoppingTime_eq_one_or_selects r Finset.univ x v with ht | ⟨i,hi⟩
    · rw [ht] at hEarly
      norm_num at hEarly
    · have he : v i<1/2 := hi.2.trans_lt hEarly
      have hp := π.halfReplay_selects_of_early r x u hu i hi he
      rw [π.reward_eq_of_selects r Finset.univ x v hvD hi,
        π.halfReplay.reward_eq_of_selects r Finset.univ x u hDistinct hp]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hT0)
  · have hT : 1/2≤π.stoppingTime r Finset.univ x v := le_of_not_gt hEarly
    have hR : π.reward r Finset.univ x v≤H :=
      (π.reward_le_maximum r Finset.univ x v).trans (Instance.maximum_le x hH (fun i => (hx i).2))
    have hScale : H≤2*H*π.stoppingTime r Finset.univ x v := by
      have h := mul_le_mul_of_nonneg_left hT (show 0≤2*H by positivity)
      linarith only [h]
    exact hR.trans (hScale.trans (le_add_of_nonneg_left hR0))

lemma measurable_halfReplayObservation : Measurable halfReplayObservation := by
  rw [measurable_comap_iff]
  let code : Option (ℝ × ℝ) → Unit ⊕ (ℝ × ℝ) :=
    fun o => if o=none ∨ observationTime o<1/2 then Sum.inl () else
      Sum.inr (observationTime o-1/2,observationValue o)
  have hm : Measurable code := Measurable.ite
    (measurableSet_observation_none.union (measurableSet_lt measurable_observationTime measurable_const))
    measurable_const (measurable_inr.comp ((measurable_observationTime.sub_const _).prodMk measurable_observationValue))
  convert hm using 1
  funext o
  change (match halfReplayObservation o with | none => Sum.inl () | some a => Sum.inr a)=code o
  cases o with
  | none => rfl
  | some a =>
    change (match (if (1/2:ℝ)≤a.1 then some (a.1-1/2,a.2) else none) with
      | none => Sum.inl () | some z => Sum.inr z)=
      (if some a=none ∨ a.1<1/2 then Sum.inl () else Sum.inr (a.1-1/2,a.2))
    by_cases h : 1/2≤a.1
    · rw [if_pos h,if_neg (by simp only [Option.some_ne_none,false_or]; exact not_lt.mpr h)]
    · rw [if_neg h,if_pos (Or.inr (lt_of_not_ge h))]

lemma Policy.halfReplay_isMeasurable [MeasurableSpace Seed] (π : Policy Seed n) (hπ : π.IsMeasurable) :
    π.halfReplay.IsMeasurable := by
  let Ω := Seed × (ℝ × (Fin n × (ℝ × History n)))
  have hH : Measurable (fun q : Ω => halfReplayHistory q.2.2.2.2) := by
    apply measurable_pi_lambda
    intro j
    exact measurable_halfReplayObservation.comp ((measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have ht : Measurable (fun q : Ω => q.2.1) := measurable_fst.comp measurable_snd
  have hdec := hπ.comp (measurable_fst.prodMk ((ht.sub_const (1/2)).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk hH))))
  exact Measurable.ite ((measurableSet_le measurable_const ht).inter
    (measurableSet_lt ht measurable_const)) hdec measurable_const

noncomputable def RandomizedPolicy.halfReplay (π : RandomizedPolicy n) : RandomizedPolicy n where
  Seed := π.Seed
  seedLaw := π.seedLaw
  rule := π.rule.halfReplay
  measurable_rule := π.rule.halfReplay_isMeasurable π.measurable_rule

noncomputable def RandomizedPolicy.halfSwapWorld (π : RandomizedPolicy n) (ω : π.World) : π.World :=
  (ω.1,(fun j => halfIntervalSwap (ω.2.1 j)),ω.2.2)

lemma RandomizedPolicy.halfSwapWorld_measurePreserving (π : RandomizedPolicy n) (P : Instance n) :
    MeasurePreserving π.halfSwapWorld (P.worldLaw π.seedLaw) (P.worldLaw π.seedLaw) :=
  (MeasurePreserving.id _).prod
    ((measurePreserving_pi _ _ (fun _ : Fin n => halfIntervalSwap_measurePreserving)).prod (MeasurePreserving.id _))

lemma RandomizedPolicy.halfReplay_expectedDuration_ge (π : RandomizedPolicy n) (P : Instance n) :
    1/2≤π.halfReplay.expectedDuration P := by
  have H : ∀ᵐ ω : π.World ∂P.worldLaw π.seedLaw, (1/2:ℝ)≤π.halfReplay.realizedDuration ω := by
    filter_upwards [P.world_clocks_mem_unitInterval π.seedLaw,P.world_clocks_lt_one_ae π.seedLaw]
      with ω hu hu1
    exact π.rule.halfReplay_duration_ge ω.2.2 ω.1 ω.2.1 (fun i => ⟨(hu i).1,hu1 i⟩)
  simpa only [expectedDuration,integral_const,probReal_univ,smul_eq_mul,one_mul] using
    integral_mono_ae (integrable_const (1/2:ℝ)) (π.halfReplay.integrable_realizedDuration P) H

lemma RandomizedPolicy.halfReplay_expectedReward_comparison (π : RandomizedPolicy n) (P : Instance n)
    {H : ℝ} (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H) :
    π.expectedReward P≤π.halfReplay.expectedReward P+2*H*π.expectedDuration P := by
  let ν := P.worldLaw π.seedLaw
  have hP := P.integrable_maximum_of_bounded hcap
  have hMP := π.halfSwapWorld_measurePreserving P
  have hR : Integrable (fun ω => π.realizedReward (π.halfSwapWorld ω)) ν :=
    hMP.integrable_comp_of_integrable (π.integrable_realizedReward P hP)
  have hT : Integrable (fun ω => π.realizedDuration (π.halfSwapWorld ω)) ν :=
    hMP.integrable_comp_of_integrable (π.integrable_realizedDuration P)
  have h := integral_mono_ae hR ((π.halfReplay.integrable_realizedReward P hP).add (hT.const_mul (2*H)))
    (show ∀ᵐ ω : π.World ∂ν,π.realizedReward (π.halfSwapWorld ω)≤
      π.halfReplay.realizedReward ω+2*H*π.realizedDuration (π.halfSwapWorld ω) by
      filter_upwards [P.world_clocks_mem_unitInterval π.seedLaw,P.world_clocks_lt_one_ae π.seedLaw,
        P.world_clocks_distinct π.seedLaw,P.world_values_mem_Icc_ae π.seedLaw hcap] with ω hu hu1 hd hx
      exact π.rule.halfReplay_reward_comparison ω.2.2 ω.1 ω.2.1
        (fun i => ⟨(hu i).1,hu1 i⟩) hd hH hx)
  have hNew : Integrable (fun ω : π.World => π.halfReplay.realizedReward ω) ν :=
    π.halfReplay.integrable_realizedReward P hP
  change (∫ ω : π.World,π.realizedReward (π.halfSwapWorld ω) ∂ν)≤
    ∫ ω : π.World,π.halfReplay.realizedReward ω+2*H*π.realizedDuration (π.halfSwapWorld ω) ∂ν at h
  rw [integral_add hNew (hT.const_mul (2*H)),integral_const_mul] at h
  have h₁ : (∫ ω,π.realizedReward (π.halfSwapWorld ω) ∂ν)=π.expectedReward P :=
    hMP.hasLaw.integral_comp π.measurable_realizedReward.aestronglyMeasurable
  have h₂ : (∫ ω,π.realizedDuration (π.halfSwapWorld ω) ∂ν)=π.expectedDuration P :=
    hMP.hasLaw.integral_comp π.measurable_realizedDuration.aestronglyMeasurable
  exact h₁.symm.le.trans (h.trans_eq (congrArg₂ (·+·) rfl (congrArg (fun t => 2*H*t) h₂)))

/-- Unit-horizon form of `lem:half-interval-duration`, for any optimizer. -/
theorem RandomizedPolicy.optimal_expectedDuration_half_interval (π : RandomizedPolicy n) (P : Instance n)
    {H w c : ℝ} (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (hw : 0<w) (hc : 0<c) (hopt : π.scalarObjective P w c=optimalScalarValue P w c) :
    c/(2*(c+2*w*H))≤π.expectedDuration P := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hR := π.halfReplay_expectedReward_comparison P hH hcap
  have hT := π.halfReplay_expectedDuration_ge P
  have hJ := scalarObjective_le_optimal π.halfReplay P hP hw.le hc.le
  rw [← hopt,π.halfReplay.scalarObjective_eq P hP,π.scalarObjective_eq P hP] at hJ
  have h₁ := mul_le_mul_of_nonneg_left hR hw.le
  have h₂ := mul_le_mul_of_nonneg_left hT hc.le
  have hScale : c/2≤(c+2*w*H)*π.expectedDuration P := by nlinarith only [hJ,h₁,h₂]
  apply (div_le_iff₀ (by positivity : 0<2*(c+2*w*H))).mpr
  nlinarith only [hScale]

/-- Remaining-horizon form, with physical elapsed duration `u T`. -/
theorem Instance.valuePolicy_expectedDuration_half_interval (P : Instance n)
    {H w c u : ℝ} (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (hw : 0<w) (hc : 0<c) (hu : 0<u) :
    c*u^2/(2*(c*u+2*w*H))≤
      u*(P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le (mul_pos hc hu).le).expectedDuration P := by
  let π := P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le (mul_pos hc hu).le
  have h := π.optimal_expectedDuration_half_interval P hH hcap hw (mul_pos hc hu)
    (P.valuePolicy_optimal (P.integrable_maximum_of_bounded hcap) hw (mul_pos hc hu).le)
  calc
    _ = u*(c*u/(2*(c*u+2*w*H))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hu.le

end ProphetSecretary.Model
