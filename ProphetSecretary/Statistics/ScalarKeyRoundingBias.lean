import ProphetSecretary.Statistics.ScalarKeyRoundedValue

/-! # Deterministic fixed-point bias under uniform-grid rounding -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ} {k : Fin n → ℕ} [∀ i, NeZero (k i)]

lemma scalarKeyNormalizedValue_rounded_residual (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (x : ScalarPlannerState n)
    (hx : (scalarKeyRecursion y).isEmpty x=false) (N : ℕ) (hN : 0<N) :
    |scalarPlannerNormalizedValue y hy x-finiteRankStep (scalarKeyRoundedRecursion y N hN)
      (independentKeySeedLaw n) (scalarPlannerNormalizedValue y hy) x|≤
      (4+(((plannerActive y x.1).card:ℝ)+1)^2)/(4*(N:ℝ)) := by
  let F := scalarPlannerReferenceIntegrand y hy x
  let A := plannerActive y x.1
  let p := plannerPositiveProbability y
  let L := ∫ s,F (independentKeyTransition A p s.1 s.2) ∂independentKeySeedLaw n
  let R := ∫ s,F (independentKeyRoundedTransition A p N hN s) ∂independentKeySeedLaw n
  have hL : (∫ seed, (let o := (scalarKeyRecursion y).sample x seed
      (scalarKeyRecursion y).payoff x o
        (scalarPlannerNormalizedValue y hy ((scalarKeyRecursion y).child x o))) ∂independentKeySeedLaw n)=L :=
    integral_congr_ae (ae_of_all _ (fun s => scalarKeyPayoff_at_normalizedChild y hy hcap x _))
  have hR : (∫ seed, (let o := (scalarKeyRoundedRecursion y N hN).sample x seed
      (scalarKeyRoundedRecursion y N hN).payoff x o
        (scalarPlannerNormalizedValue y hy ((scalarKeyRoundedRecursion y N hN).child x o))) ∂independentKeySeedLaw n)=R :=
    integral_congr_ae (ae_of_all _ (fun s => scalarKeyPayoff_at_normalizedChild y hy hcap x _))
  have hFix := scalarKeyNormalizedValue_fixed y hy hcap x hx
  rw [hL] at hFix
  have hErr : |L-R|≤(4+((A.card:ℝ)+1)^2)/(N:ℝ) := independentKeyRoundedExpectation_error A p N hN F
    (measurable_scalarPlannerReferenceIntegrand y hy x) (scalarPlannerReferenceIntegrand_bounds y hy hcap x)
    (scalarPlannerReferenceIntegrand_fraction_lipschitz y hy x)
  rw [finiteRankStep,show (scalarKeyRoundedRecursion y N hN).isEmpty x=false from hx]
  simp only [Bool.false_eq_true,if_false]
  change |scalarPlannerNormalizedValue y hy x-((scalarKeyRecursion y).offset x+(1/4)*_)|≤_
  rw [hR,hFix,show ∀ a b c : ℝ, (a+(1/4)*b)-(a+(1/4)*c)=(1/4)*(b-c) by intros; ring,
    abs_mul,show |(1/4:ℝ)|=1/4 by norm_num]
  exact (mul_le_mul_of_nonneg_left hErr (by norm_num : (0:ℝ)≤1/4)).trans_eq (by ring)

/-- The bias bound is uniform over all unseen subsets and all normalized
horizon/duration states of the finite instance. -/
theorem scalarKeyRoundedValue_error (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (N : ℕ) (hN : 0<N) (x : ScalarPlannerState n) :
    |scalarPlannerNormalizedValue y hy x-scalarKeyRoundedValue y N hN x|≤
      (4+((n:ℝ)+1)^2)/(3*(N:ℝ)) := by
  let D := scalarKeyRoundedRecursion y N hN
  let E := (4+((n:ℝ)+1)^2)/(4*(N:ℝ))
  have hres (x' : ScalarPlannerState n) : |scalarPlannerNormalizedValue y hy x'-
      finiteRankStep D (independentKeySeedLaw n) (scalarPlannerNormalizedValue y hy) x'|≤E := by
    cases hx : D.isEmpty x'
    · have h := scalarKeyNormalizedValue_rounded_residual y hy hcap x' hx N hN
      refine h.trans ?_
      have hc : ((plannerActive y x'.1).card:ℝ)≤n := by exact_mod_cast ((plannerActive y x'.1).card_le_univ.trans_eq (Fintype.card_fin n))
      dsimp only [E]
      gcongr
    · rw [finiteRankStep,if_pos hx]
      have he : D.emptyValue x'=scalarPlannerNormalizedValue y hy x' := scalarPlannerNormalizedValue_empty y hy x' hx
      rw [he,sub_self,abs_zero]
      dsimp only [E]
      positivity
  have h := finiteRank_distance_le D (scalarKeyRoundedRecursion_measurable y N hN)
    (independentKeySeedLaw n) (fun x => (plannerActive y x.1).card)
    (scalarKeyRoundedRecursion_rank y N hN) (scalarKeyRecursion_coefficient_bounds y)
    (fun _ o a _ _ => scalarKeyPayoff_bounds y hcap o a) (fun _ o => scalarKeyPayoff_lipschitz y o)
    (scalarPlannerNormalizedValue y hy) (scalarKeyRoundedValue y N hN)
    (measurable_scalarPlannerNormalizedValue y hy) (measurable_scalarKeyRoundedValue y N hN)
    (scalarPlannerNormalizedValue_bounds y hy hcap) (scalarKeyRoundedValue_bounds y hcap N hN)
    (scalarKeyRoundedValue_fixed y N hN) E (by dsimp only [E]; positivity) hres x
  exact h.trans_eq (by dsimp only [E]; ring)

lemma scalarKeyRoundedValue_bias_tolerance (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (N : ℕ) (hN : 0<N)
    (x : ScalarPlannerState n) {h : ℝ} (hh : 0<h)
    (hgrid : scalarPlannerWeight y x.1*(4+((n:ℝ)+1)^2)/h≤N) :
    |scalarPlannerValue y hy x-scalarPlannerWeight y x.1*scalarKeyRoundedValue y N hN x|≤h/3 := by
  have hb := scalarPlannerWeight_pos y x.1
  have he : scalarPlannerValue y hy x=scalarPlannerWeight y x.1*scalarPlannerNormalizedValue y hy x := by
    rw [scalarPlannerNormalizedValue,mul_div_cancel₀ _ hb.ne']
  rw [he,←mul_sub,abs_mul,abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (scalarKeyRoundedValue_error y hy hcap N hN x) hb.le).trans ?_
  have hprod := (div_le_iff₀ hh).1 hgrid
  calc
    _ = (scalarPlannerWeight y x.1*(4+((n:ℝ)+1)^2))/(3*(N:ℝ)) := by ring
    _ ≤ h/3 := (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<3)).2 (by nlinarith only [hprod])

end ProphetSecretary.Statistics
