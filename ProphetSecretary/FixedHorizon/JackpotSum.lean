import ProphetSecretary.FixedHorizon.JackpotLocal

/-! # Aggregating empirical-clock improvements over an actual stopped path -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Reach.ZeroReach

variable {n N : ℕ}

noncomputable def referenceDelay (u : Fin n → ℝ) (b : Fin n → Bool) (i : Fin n) : ℝ :=
  (afterCandidate Finset.univ u b i - u i)/(1-u i)

lemma afterCandidate_bounds (u : Fin n → ℝ) (b : Fin n → Bool) (i : Fin n) (hu : u i < 1) :
    u i ≤ afterCandidate Finset.univ u b i ∧ afterCandidate Finset.univ u b i ≤ 1 :=
  ⟨firstAccepted_lower hu.le (fun _ hj _ => (Finset.mem_filter.mp hj).2.le),
    firstAccepted_le_terminal _ _ _⟩

lemma referenceDelay_mem (u : Fin n → ℝ) (b : Fin n → Bool) (i : Fin n) (hu : u i < 1) :
    referenceDelay u b i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := afterCandidate_bounds u b i hu
  exact ⟨div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu.le),
    (div_le_one (sub_pos.mpr hu)).mpr (sub_le_sub_right h2 _)⟩

noncomputable def compensatedCost (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (x u : Fin n → ℝ) (b : Fin n → Bool) (i : Fin n) (ω : Fin N → ℝ) : ℝ :=
  let s := afterCandidate Finset.univ u b i
  reachedActionGap π r x u i (b i) ω *
    ((empiricalCDF ω (u i) - u i) - (empiricalCDF ω s - s) -
      referenceDelay u b i * (empiricalCDF ω (u i) - u i))

lemma sum_badTime_le (π : RandomizedPolicy (n+N)) (r : π.Seed)
    (x u : Fin n → ℝ) (ω : Fin N → ℝ) (hu : ∀ i, u i ≤ 1)
    (hinj : Function.Injective u) (d : ℝ) :
    (∑ i : Fin n, if π.simulateZeros.rule.Reaches (r,ω) x u i then
      if π.simulateZeros.rule.action (r,ω) Finset.univ x u i then badTime d (u i) ω else 0
      else 0) ≤ badTime d (π.simulateZeros.rule.stoppingTime (r,ω) Finset.univ x u) ω := by
  let R := π.simulateZeros.rule
  let τ := R.stoppingTime (r,ω) Finset.univ x u
  let f := fun i : Fin n => if R.Reaches (r,ω) x u i then
    if R.action (r,ω) Finset.univ x u i then badTime d (u i) ω else 0 else 0
  have hex (i : Fin n) (hi : f i ≠ 0) : u i = τ := by
    unfold f at hi
    split_ifs at hi with hR hA
    · exact le_antisymm hR (R.stoppingTime_le_of_accepted _ _ _ _ _
        ((R.mem_accepted _ _ _ _ _).mpr ⟨Finset.mem_univ _,hA⟩))
    all_goals contradiction
  change (∑ i, f i) ≤ badTime d τ ω
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ hji
      by_contra hne
      exact hji (hinj ((hex j hne).trans (hex i hi).symm)))]
    rw [← hex i hi]
    have hn := badTime_bound (d := d) (ω := ω) (hu i)
    unfold f
    split_ifs <;> first | exact le_rfl | exact hn
  · rw [Finset.sum_eq_zero (fun i _ => not_not.mp (not_exists.mp h i))]
    exact badTime_bound (R.stoppingTime_le_one _ _ _ _)

theorem path_charge (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (π : RandomizedPolicy (n+N)) (r : π.Seed) (x u : Fin n → ℝ)
    (ω : Fin N → ℝ) (hinj : Function.Injective u) (hu : ∀ i, u i ∈ Ico (0:ℝ) 1)
    {ρ z d : ℝ} (hz : 0 < z) (hρ : 0 < ρ) (hd : 4*d ≤ ρ*z) :
    let π₀ := (P.valuePolicy hP zero_le_one hz.le).rule
    let b := π₀.action () Finset.univ x u
    let τ := π.simulateZeros.rule.stoppingTime (r,ω) Finset.univ x u
    simulatedClockError π (x,u,r,ω) - referenceClockError π π₀ (x,u,r,ω) -
      ρ * π.simulateZeros.rule.reachedBellmanLoss P 1 z (r,ω) x u ≤
    (∑ i, nearCharge ρ z (x i) (P.continuationAtArrival 1 z x u i) (u i) ω)
      + badTime d τ ω + ∑ i, compensatedCost π r x u b i ω := by
  let π₀ := (P.valuePolicy hP zero_le_one hz.le).rule
  let b := π₀.action () Finset.univ x u
  let R := π.simulateZeros.rule
  let τ := R.stoppingTime (r,ω) Finset.univ x u
  let f := fun t => empiricalCDF ω t - t
  let v := fun i => P.continuationAtArrival 1 z x u i
  have hpath := policy_discrepancy_telescope R π₀ (r,ω) () x u f hinj (fun i => (hu i).2.le)
  change f τ - f (π₀.stoppingTime () Finset.univ x u) -
      ρ*R.reachedBellmanLoss P 1 z (r,ω) x u ≤
      (∑ i, nearCharge ρ z (x i) (v i) (u i) ω) + badTime d τ ω +
        ∑ i, compensatedCost π r x u b i ω
  have hb := sum_badTime_le π r x u ω (fun i => (hu i).2.le) hinj d
  apply le_trans _ (add_le_add (add_le_add le_rfl hb) le_rfl)
  unfold τ
  rw [hpath,Policy.reachedBellmanLoss,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hT := referenceDelay_mem u b i (hu i).2
  have hv : z*(1-u i) ≤ v i := by
    rw [show v i = outsideContinuation P z i u (u i) from actual_continuation_eq P z x u i]
    exact outsideContinuation_floor P hP hz i u (u i) ⟨(hu i).1,(hu i).2.le⟩
  have hop : b i = true ↔ v i ≤ x i := actual_optimal_action_eq P hP hz x u i
  have hloc := local_action_bound (x := x i) ω (hu i).2 hz hρ hd hT hv (R.action (r,ω) Finset.univ x u i)
  by_cases hr : R.Reaches (r,ω) x u i
  · simp only [show π.simulateZeros.rule = R from rfl,hr,if_true]
    change (((if R.action (r,ω) Finset.univ x u i then (1:ℝ) else 0) -
        (if b i then (1:ℝ) else 0)) * (f (u i) - f (afterCandidate Finset.univ u b i))) -
        ρ * R.arrivalBellmanLoss P 1 z (r,ω) x u i ≤
      nearCharge ρ z (x i) (v i) (u i) ω +
        (if R.action (r,ω) Finset.univ x u i then badTime d (u i) ω else 0)
        + compensatedCost π r x u b i ω
    unfold compensatedCost reachedActionGap Policy.arrivalBellmanLoss
    simp only [show π.simulateZeros.rule = R from rfl,hr,if_true,one_mul,hop]
    unfold f
    unfold v at hloc ⊢
    linarith only [hloc]
  · have hneg : ¬π.simulateZeros.rule.Reaches (r,ω) x u i := hr
    simp only [hr,hneg,if_false,compensatedCost,reachedActionGap,zero_mul,mul_zero,
      sub_zero,add_zero]
    exact nearCharge_nonneg _ _ _ _ _ _

end ProphetSecretary.FixedHorizon
