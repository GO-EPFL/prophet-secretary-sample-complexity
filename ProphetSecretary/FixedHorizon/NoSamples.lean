import ProphetSecretary.Model.TrainingZeroSimulation
import ProphetSecretary.Model.CompetitiveBasic

/-!
# The no-sample obstruction at every length at least two

We compare the two deterministic assignments of a pair of positive values
on the same random clocks and learner seed. A ratio strictly above one half
would force the probability of accepting the first value to increase by
a fixed amount at each step of a geometric sequence.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open Model

namespace NoSamples

noncomputable def fixedPair (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) : Instance 2 where
  law i := Measure.dirac (x i)
  probability _ := inferInstance
  nonnegative i := by simpa using hx i

lemma fixedPair_law (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (fixedPair x hx).valuesLaw = Measure.dirac x := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin 2 => Instance.uniformClock)
    (f := fun i _ => x i) (fun _ => measurable_const.aemeasurable)
  simpa only [Measure.map_const,measure_univ,one_smul,Instance.valuesLaw,fixedPair] using h.symm

lemma fixedPair_max (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (fixedPair x hx).expectedMaximum = Instance.maximum x := by
  rw [Instance.expectedMaximum, fixedPair_law, integral_dirac]

lemma fixedPair_int (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Integrable Instance.maximum (fixedPair x hx).valuesLaw := by
  rw [fixedPair_law]
  exact integrable_dirac (by simp)

lemma empty_training_law (P Q : Instance 2) :
    P.reservoirLaw 0 = Q.reservoirLaw 0 := by
  have h : (fun i => fun _ : Fin 0 => P.law i) =
      (fun i => fun _ : Fin 0 => Q.law i) := by
    funext i k
    exact Fin.elim0 k
  exact congrArg (fun a : Fin 2 → Fin 0 → Measure ℝ =>
    Measure.pi (fun i => Measure.pi (a i))) h

abbrev Play (L : Learner 2 0) := (Fin 2 → ℝ) × (Reservoir 2 0 × L.Seed)

noncomputable def playLaw (L : Learner 2 0) : Measure (Play L) :=
  (Instance.clocksLaw 2).prod (((fixedPair (fun _ => 0) (fun _ => le_rfl)).reservoirLaw 0).prod
    L.seedLaw)

instance playLaw_probability (L : Learner 2 0) : IsProbabilityMeasure (playLaw L) := by
  unfold playLaw
  infer_instance

noncomputable def payoff (L : Learner 2 0) (x : Fin 2 → ℝ) (p : Play L) : ℝ :=
  L.policy.reward p.2 Finset.univ x p.1

lemma play_map (L : Learner 2 0) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    MeasurePreserving (fun p : Play L => (x,p)) (playLaw L)
      ((fixedPair x hx).worldLaw (((fixedPair x hx).reservoirLaw 0).prod L.seedLaw)) := by
  refine ⟨measurable_const.prodMk measurable_id, ?_⟩
  rw [Instance.worldLaw, fixedPair_law, Measure.dirac_prod,
    empty_training_law (fixedPair x hx) (fixedPair (fun _ => 0) (fun _ => le_rfl))]
  rfl

lemma payoff_integrable (L : Learner 2 0) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Integrable (payoff L x) (playLaw L) :=
  (play_map L x hx).integrable_comp_of_integrable
    ((L.randomizedPolicy (fixedPair x hx)).integrable_realizedReward _ (fixedPair_int x hx))

lemma payoff_bound (L : Learner 2 0) {ρ : ℝ} (hL : L.Guarantees ρ)
    (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) (hpos : 0 < Instance.maximum x) :
    ρ * Instance.maximum x ≤ ∫ p, payoff L x p ∂playLaw L := by
  let P := fixedPair x hx
  have hp : P.HasPositiveFiniteMaximum := ⟨fixedPair_int x hx, by
    rw [show P.expectedMaximum = _ from fixedPair_max x hx]
    exact hpos⟩
  have h := hL P hp
  rw [show P.expectedMaximum = _ from fixedPair_max x hx] at h
  have hmap := play_map L x hx
  have he := integral_map (μ := playLaw L) hmap.measurable.aemeasurable
    (L.randomizedPolicy P).measurable_realizedReward.aestronglyMeasurable
  rw [hmap.map_eq] at he
  exact h.trans_eq he

noncomputable def firstAccept (L : Learner 2 0) (x : ℝ) (p : Play L) : ℝ :=
  let i : Fin 2 := if p.1 0 < p.1 1 then 0 else 1
  if L.policy.action p.2 Finset.univ (fun _ => x) p.1 i = true then 1 else 0

lemma firstAccept_mem (L : Learner 2 0) (x : ℝ) (p : Play L) :
    firstAccept L x p ∈ Icc (0:ℝ) 1 := by
  unfold firstAccept
  dsimp only
  split_ifs <;> norm_num

lemma firstAccept_integrable (L : Learner 2 0) (x : ℝ) :
    Integrable (firstAccept L x) (playLaw L) := by
  have hm (i : Fin 2) : Measurable (fun p : Play L =>
      L.policy.action p.2 Finset.univ (fun _ => x) p.1 i) :=
    L.policy.measurable_action L.policy_isMeasurable measurable_snd
      (fun _ => measurable_const) (fun j => (measurable_pi_apply j).comp measurable_fst) _ _
  have hs : MeasurableSet {p : Play L | p.1 0 < p.1 1} :=
    measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_fst)
  have hm' : Measurable (fun p : Play L =>
      L.policy.action p.2 Finset.univ (fun _ => x) p.1
        (if p.1 0 < p.1 1 then 0 else 1)) := by
    have he : Measurable (fun p : Play L =>
        if p.1 0 < p.1 1 then L.policy.action p.2 Finset.univ (fun _ => x) p.1 0
        else L.policy.action p.2 Finset.univ (fun _ => x) p.1 1) :=
      Measurable.ite hs (hm 0) (hm 1)
    convert he using 1
    funext p
    split <;> rfl
  have hf : Measurable (firstAccept L x) :=
    Measurable.ite (measurableSet_eq_fun hm' measurable_const) measurable_const measurable_const
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (firstAccept_mem L x p).1]
  exact (firstAccept_mem L x p).2

lemma first_accept_reward (L : Learner 2 0) (p : Play L) (x : Fin 2 → ℝ)
    (i j : Fin 2) (hcover : ∀ k : Fin 2, k = i ∨ k = j)
    (hle : p.1 i < p.1 j) (ht : p.1 i ≤ 1) (hu : Function.Injective p.1)
    (hi : (if p.1 0 < p.1 1 then (0:Fin 2) else 1) = i)
    (hx : 0 ≤ x j) :
    payoff L x p ≤ x j + (x i - x j) * firstAccept L (x i) p := by
  have hmin (k : Fin 2) : p.1 i ≤ p.1 k := by
    rcases hcover k with rfl | rfl
    · exact le_rfl
    · exact hle.le
  have hhistory : history Finset.univ x p.1 (p.1 i) =
      history Finset.univ (fun _ => x i) p.1 (p.1 i) := by
    funext k
    simp [history, not_lt.mpr (hmin k)]
  have hact : L.policy.action p.2 Finset.univ x p.1 i =
      L.policy.action p.2 Finset.univ (fun _ => x i) p.1 i := by
    rw [Policy.action, Policy.action, hhistory]
  unfold firstAccept
  dsimp only
  rw [hi, ← hact]
  by_cases ha : L.policy.action p.2 Finset.univ x p.1 i = true
  · rw [if_pos ha, mul_one, add_sub_cancel]
    have hm := (L.policy.mem_accepted p.2 Finset.univ x p.1 i).mpr ⟨Finset.mem_univ _,ha⟩
    have hfirst := (L.policy.le_stoppingTime_iff p.2 Finset.univ x p.1 (p.1 i)).mpr
      ⟨ht,fun k _ => hmin k⟩
    have hsel : L.policy.Selects p.2 Finset.univ x p.1 i := ⟨hm,
      le_antisymm hfirst (L.policy.stoppingTime_le_of_accepted _ _ _ _ _ hm)⟩
    exact (L.policy.reward_eq_of_selects _ _ _ _ hu hsel).le
  · rw [if_neg ha, mul_zero, add_zero]
    by_cases hs : ∃ k, L.policy.ActualSelects p.2 Finset.univ x p.1 k
    · obtain ⟨k,hk⟩ := hs
      rcases hcover k with hki | hkj
      · subst k
        exact (ha ((L.policy.mem_accepted _ _ _ _ _).mp hk.1.1).2).elim
      · rw [payoff, L.policy.reward_eq_of_actualSelects _ _ _ _ hk, hkj]
    · push Not at hs
      rw [payoff, L.policy.reward_eq_zero_of_no_actualSelection _ _ _ _ hs]
      exact hx

lemma pair_reward (L : Learner 2 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : Play L) (ht : ∀ i, p.1 i ≤ 1) (hu : Function.Injective p.1) :
    payoff L ![x,y] p + payoff L ![y,x] p ≤
      y+x+(y-x)*(firstAccept L y p-firstAccept L x p) := by
  have h01 : p.1 0 ≠ p.1 1 := hu.ne (by decide)
  rcases h01.lt_or_gt with h | h
  · have hc : ∀ k : Fin 2, k=0 ∨ k=1 := by decide
    have h1 := first_accept_reward L p ![x,y] 0 1 hc h (ht 0) hu (if_pos h) hy
    have h2 := first_accept_reward L p ![y,x] 0 1 hc h (ht 0) hu (if_pos h) hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    linarith only [h1,h2]
  · have hc : ∀ k : Fin 2, k=1 ∨ k=0 := by decide
    have h1 := first_accept_reward L p ![x,y] 1 0 hc h (ht 1) hu (if_neg (not_lt.mpr h.le)) hx
    have h2 := first_accept_reward L p ![y,x] 1 0 hc h (ht 1) hu (if_neg (not_lt.mpr h.le)) hy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    linarith only [h1,h2]

noncomputable def acceptance (L : Learner 2 0) (x : ℝ) : ℝ :=
  ∫ p, firstAccept L x p ∂playLaw L

lemma acceptance_mem (L : Learner 2 0) (x : ℝ) : acceptance L x ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun p => (firstAccept_mem L x p).1), ?_⟩
  have h := integral_mono (firstAccept_integrable L x) (integrable_const (1 : ℝ))
    (fun p => (firstAccept_mem L x p).2)
  simpa [acceptance] using h

lemma pair_expectation (L : Learner 2 0) {ρ : ℝ} (hL : L.Guarantees ρ)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    2 * ρ * y ≤ y+x+(y-x)*(acceptance L y-acceptance L x) := by
  have hy := hx.trans hxy
  have h0 : ∀ i, 0 ≤ ![x,y] i := by intro i; fin_cases i <;> simp <;> linarith
  have h1 : ∀ i, 0 ≤ ![y,x] i := by intro i; fin_cases i <;> simp <;> linarith
  have hmax : Instance.maximum ![x,y] = y := by
    apply le_antisymm _ (Instance.le_maximum ![x,y] 1)
    apply Instance.maximum_le _ hy.le
    intro i
    fin_cases i <;> simp [hxy.le]
  have hmax' : Instance.maximum ![y,x] = y := by
    apply le_antisymm _ (Instance.le_maximum ![y,x] 0)
    apply Instance.maximum_le _ hy.le
    intro i
    fin_cases i <;> simp [hxy.le]
  have hleft := payoff_bound L hL ![x,y] h0 (by rw [hmax]; exact hy)
  have hright := payoff_bound L hL ![y,x] h1 (by rw [hmax']; exact hy)
  rw [hmax] at hleft
  rw [hmax'] at hright
  have hclock : MeasurePreserving (fun p : Play L => p.1) (playLaw L) (Instance.clocksLaw 2) :=
    measurePreserving_fst
  have hf := payoff_integrable L ![x,y] h0
  have hg := payoff_integrable L ![y,x] h1
  have hf' := firstAccept_integrable L y
  have hg' := firstAccept_integrable L x
  have hsum := integral_mono_ae (hf.add hg)
    ((integrable_const (y+x)).add ((hf'.sub hg').const_mul (y-x))) (by
      filter_upwards [hclock.quasiMeasurePreserving.ae (Instance.clocks_mem_unitInterval (n:=2)),
        hclock.quasiMeasurePreserving.ae (Instance.clocks_pairwise_distinct (n:=2))] with p ht hu
      exact pair_reward L hx.le hy.le p (fun i => (ht i).2) hu)
  simp only [Pi.add_apply] at hsum
  rw [integral_add hf hg, integral_add (integrable_const (y+x)) ((hf'.sub hg').const_mul (y-x)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hsum
  simp only [Pi.sub_apply] at hsum
  rw [integral_sub hf' hg'] at hsum
  unfold acceptance
  linarith only [hleft,hright,hsum]

theorem pair_no_samples (L : Learner 2 0) {ρ : ℝ} (hL : L.Guarantees ρ) :
    ρ ≤ 1/2 := by
  by_contra! hρ
  let δ := ρ-1/2
  have hd : 0 < δ := sub_pos.mpr hρ
  let R := 1 + 1/δ
  have hR : 1 < R := lt_add_of_pos_right _ (by positivity)
  have he : δ * R = δ+1 := by unfold R; field_simp
  have hinc {x : ℝ} (hx : 0 < x) : δ ≤ acceptance L (R*x) - acceptance L x := by
    have hxy : x < R*x := by nlinarith
    have h := pair_expectation L hL hx hxy
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
    have hd' : ρ = δ+1/2 := by unfold δ; ring
    rw [hd'] at h
    nlinarith only [h,congrArg (fun a => a*x) he,mul_pos hd hx]
  have hg (k : ℕ) : (k:ℝ)*δ ≤ acceptance L (R^k) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact (acceptance_mem L _).1
    | succ k ih =>
      have h := hinc (pow_pos (zero_lt_one.trans hR) k)
      rw [Nat.cast_succ, pow_succ', add_mul,one_mul]
      linarith only [h,ih]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  exact (not_lt_of_ge ((hg k).trans (acceptance_mem L _).2)) ((div_lt_iff₀ hd).mp hk)

end NoSamples

/-- No-sample algorithms cannot beat one half at any horizon with at least two identities. -/
theorem no_samples_le_half {n : ℕ} (hn : 2 ≤ n) (L : Learner n 0) {ρ : ℝ}
    (hL : L.Guarantees ρ) : ρ ≤ 1/2 := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact NoSamples.pair_no_samples (L.removeZeros (n:=2) (N:=N))
    (L.removeZeros_guarantees (n:=2) (N:=N) hL)

end ProphetSecretary.FixedHorizon
