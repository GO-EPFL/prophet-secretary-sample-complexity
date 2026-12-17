import ProphetSecretary.FixedHorizon.JackpotSum
import ProphetSecretary.FixedHorizon.JackpotOutside

/-! # Integrating the pathwise identity over the extra clock vector -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

lemma compensatedCost_integrable (π : RandomizedPolicy (n+N)) (r : π.Seed) (x u : Fin n → ℝ)
    (b : Fin n → Bool) (i : Fin n) (hN : 0 < N) (hu : u i ∈ Ico (0:ℝ) 1) :
    Integrable (compensatedCost π r x u b i) (Instance.clocksLaw N) := by
  let s := afterCandidate Finset.univ u b i
  let e := fun t (ω : Fin N → ℝ) => empiricalCDF ω t - t
  have hm (t : ℝ) : Measurable (e t) :=
    (measurable_empiricalCDF (fun j => measurable_pi_apply j) measurable_const).sub_const _
  have hs : s ∈ Icc (0:ℝ) 1 :=
    ⟨hu.1.trans (afterCandidate_bounds u b i hu.2).1,(afterCandidate_bounds u b i hu.2).2⟩
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ω : Fin N → ℝ) : |e t ω| ≤ 1 := by
    unfold e
    exact abs_le.mpr ⟨by linarith [empiricalCDF_nonnegative ω t,ht.2],
      by linarith [empiricalCDF_le_one hN ω t,ht.1]⟩
  apply Integrable.of_bound ((reachedActionGap_measurable π r x u i (b i)).mul
    (((hm (u i)).sub (hm s)).sub ((hm (u i)).const_mul (referenceDelay u b i)))).aestronglyMeasurable 3
  refine Eventually.of_forall fun ω => ?_
  change ‖reachedActionGap π r x u i (b i) ω *
    (e (u i) ω - e s ω - referenceDelay u b i * e (u i) ω)‖ ≤ 3
  rw [Real.norm_eq_abs,abs_mul]
  have hT := referenceDelay_mem u b i hu.2
  have h1 := he (u i) ⟨hu.1,hu.2.le⟩ ω
  have h2 := he s hs ω
  apply (mul_le_of_le_one_left (abs_nonneg _) (reachedActionGap_abs π r x u i (b i) ω)).trans
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hT.1]
  linarith only [abs_sub (e (u i) ω) (e s ω),h1,h2,
    mul_le_of_le_one_left (abs_nonneg (e (u i) ω)) hT.2]

lemma badTime_expected {τ : (Fin N → ℝ) → ℝ} (hτ : Measurable τ)
    (hτ01 : ∀ ω, τ ω ∈ Icc (0:ℝ) 1) (hN : 0 < N)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    Integrable (fun ω => badTime d (τ ω) ω) (Instance.clocksLaw N) ∧
      (∫ ω, badTime d (τ ω) ω ∂Instance.clocksLaw N) ≤ 8*Real.pi/d^5/N := by
  let U := fun ω => badTime d (τ ω) ω
  have hm : Measurable U := Measurable.ite (measurableSet_le
    (measurable_const.sub (measurable_empiricalCDF (fun j => measurable_pi_apply j) hτ))
    (measurable_const.mul (measurable_const.sub hτ))) (measurable_const.sub hτ) measurable_const
  have hr (ω) : U ω ∈ Icc (0:ℝ) 1 := by
    have h := hτ01 ω
    unfold U badTime
    split_ifs
    · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    · exact ⟨le_rfl,zero_le_one⟩
  refine ⟨ProphetSecretary.Reach.integrable_of_ae_unit _ hm.aestronglyMeasurable
    (Eventually.of_forall hr), far_clocks hN hd hd1 hm (Eventually.of_forall hr) ?_⟩
  filter_upwards with ω
  unfold badTime
  split_ifs with h
  · rw [sub_sub_cancel]
    exact fun _ => h
  · exact fun h => (lt_irrefl _ h).elim

noncomputable def clockCost (P : Instance n) (π : RandomizedPolicy (n+N))
    (π₀ : Policy Unit n) (ρ z : ℝ) (ω : World n (π.Seed × (Fin N → ℝ))) : ℝ :=
  simulatedClockError π ω - referenceClockError π π₀ ω -
    ρ * π.simulateZeros.rule.reachedBellmanLoss P 1 z ω.2.2 ω.1 ω.2.1

private theorem average_cost_bound (n N : ℕ)
    (f b : (Fin N → ℝ) → ℝ) (g h : Fin n → (Fin N → ℝ) → ℝ) {K : ℝ}
    (hf : Integrable f (Instance.clocksLaw N))
    (hb : Integrable b (Instance.clocksLaw N))
    (hg : ∀ i, Integrable (g i) (Instance.clocksLaw N))
    (hh : ∀ i, Integrable (h i) (Instance.clocksLaw N))
    (hmean : ∀ i, (∫ ω, h i ω ∂Instance.clocksLaw N) = 0)
    (hbound : (∫ ω, b ω ∂Instance.clocksLaw N) ≤ K)
    (hpoint : ∀ ω, f ω ≤ (∑ i, g i ω) + b ω + ∑ i, h i ω) :
    (∫ ω, f ω ∂Instance.clocksLaw N) ≤ (∑ i, ∫ ω, g i ω ∂Instance.clocksLaw N) + K := by
  have hgi := integrable_finsetSum Finset.univ (fun i _ => hg i)
  have hhi := integrable_finsetSum Finset.univ (fun i _ => hh i)
  have hgb : Integrable (fun ω => (∑ i, g i ω) + b ω) (Instance.clocksLaw N) :=
    hgi.add hb
  have hall : Integrable (fun ω => (∑ i, g i ω) + b ω + ∑ i, h i ω)
      (Instance.clocksLaw N) := hgb.add hhi
  apply (integral_mono hf hall hpoint).trans
  rw [integral_add hgb hhi,integral_add hgi hb,
    integral_finsetSum _ (fun i _ => hg i), integral_finsetSum _ (fun i _ => hh i)]
  simp only [hmean,Finset.sum_const_zero,add_zero]
  exact add_le_add le_rfl hbound

lemma simulatedTime_measurable (π : RandomizedPolicy (n+N)) (r : π.Seed) (x u : Fin n → ℝ) :
    Measurable (fun ω : Fin N → ℝ => π.simulateZeros.rule.stoppingTime (r,ω) Finset.univ x u) :=
  π.simulateZeros.rule.measurable_stoppingTime π.simulateZeros.measurable_rule
    (r := fun ω : Fin N → ℝ => (r,ω)) (x := fun _ => x) (u := fun _ => u)
    (measurable_const.prodMk measurable_id) (fun _ => measurable_const)
    (fun _ => measurable_const) Finset.univ

set_option maxHeartbeats 500000 in
theorem clockCost_average (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (π : RandomizedPolicy (n+N)) (r : π.Seed) (x u : Fin n → ℝ)
    (hN : 0 < N) (hinj : Function.Injective u) (hu : ∀ i, u i ∈ Ico (0:ℝ) 1)
    {ρ z d : ℝ} (hz : 0 < z) (hρ : 0 < ρ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hd : 4*d ≤ ρ*z)
    (hI : Integrable (fun ω => clockCost P π (P.valuePolicy hP zero_le_one hz.le).rule
       ρ z (x,u,r,ω)) (Instance.clocksLaw N)) :
    (∫ ω, clockCost P π (P.valuePolicy hP zero_le_one hz.le).rule ρ z (x,u,r,ω)
      ∂Instance.clocksLaw N) ≤
        (∑ i, nearMoment P N ρ z i x u) + 8*Real.pi/d^5/N := by
  let π₀ : Policy Unit n := (P.valuePolicy hP zero_le_one hz.le).rule
  let b := π₀.action () Finset.univ x u
  let τ := fun ω : Fin N → ℝ => π.simulateZeros.rule.stoppingTime (r,ω) Finset.univ x u
  let g := fun i => nearCharge (N := N) ρ z (x i) (P.continuationAtArrival 1 z x u i) (u i)
  let h := fun i => compensatedCost π r x u b i
  have hτ01 (ω : Fin N → ℝ) : τ ω ∈ Icc (0:ℝ) 1 :=
    ⟨π.simulateZeros.rule.stoppingTime_nonneg (r,ω) Finset.univ x u (fun i => (hu i).1),
     π.simulateZeros.rule.stoppingTime_le_one (r,ω) Finset.univ x u⟩
  obtain ⟨hbi,hbound⟩ := badTime_expected (simulatedTime_measurable π r x u) hτ01 hN hd0 hd1
  refine average_cost_bound n N _ (fun ω => badTime d (τ ω) ω) g h
    hI hbi (fun i => nearCharge_int hN hρ z (x i) (P.continuationAtArrival 1 z x u i)
      ⟨(hu i).1,(hu i).2.le⟩) (fun i => compensatedCost_integrable π r x u b i hN (hu i))
    ?_ hbound (fun ω => path_charge P hP π r x u ω hinj hu hz hρ hd)
  intro i
  obtain ⟨hts,hs⟩ := afterCandidate_bounds u b i (hu i).2
  exact reachedActionGap_compensated π r x u i (b i) hN (hu i).1 (hu i).2 hts hs

end ProphetSecretary.FixedHorizon
