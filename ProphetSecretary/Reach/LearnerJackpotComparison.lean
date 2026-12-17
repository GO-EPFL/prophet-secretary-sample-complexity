import ProphetSecretary.Probability.MultiJackpotTraining
import ProphetSecretary.Reach.RobustFinite
import ProphetSecretary.Model.LearnerConditioning
import ProphetSecretary.Model.TrainingZeroSimulation

/-! # The hard-budget learner's rare-jackpot comparison

The online multi-jackpot comparison is applied after the actual training law
has been fixed. Coupling all appended training rows then changes the bounded
zero-experiment scalar payoff by an explicit error that vanishes with the
jackpot probability. The same causal zero simulation is used throughout.
-/
open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model.MultiJackpot
variable {n N k : ℕ}

lemma appendJackpots_expectedReward_le_zero_scalar (P : Instance n) (hN : 0<N)
    (p : unitInterval) (π : RandomizedPolicy (n+N)) {H A : ℝ}
    (hH : 0≤H) (hA : 0≤A) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤H) :
    π.expectedReward (P.appendJackpots N p A hA)≤
      π.scalarObjective (P.appendZeros N) 1 (A*N*(p:ℝ))+
        20*(A*N*(p:ℝ))/Real.sqrt (N:ℝ)+H*N*(p:ℝ)+A*(N:ℝ)^2*(p:ℝ)^2 := by
  let d := A*N*(p:ℝ)
  have hd : 0≤d := mul_nonneg (mul_nonneg hA (Nat.cast_nonneg N)) p.2.1
  have hP := P.integrable_maximum_of_bounded hbound
  have hq := π.rule.meanDuration_ge_average_zeroReach_sub_discrepancy π.measurable_rule hN (P.appendZeros N) π.seedLaw
  rw [(P.appendZeros N).mean_zeroClockDiscrepancy_eq π.seedLaw] at hq
  have hdis := ProphetSecretary.Reach.ZeroReach.expected_uniform_discrepancy_le N hN
  have hq' : (∑ j : Fin N,π.rule.reachProbability (P.appendZeros N) π.seedLaw (Fin.natAdd n j))/(N:ℝ)≤
      π.expectedDuration (P.appendZeros N)+20/Real.sqrt (N:ℝ) := by
    change _-(∫ z : Fin N → ℝ,ProphetSecretary.Reach.ZeroReach.discrepancy z ∂Instance.clocksLaw N)≤
      π.expectedDuration (P.appendZeros N) at hq
    linarith only [hq,hdis]
  have hcoef := mul_le_mul_of_nonneg_left hq' hd
  have hNr : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have he : d*((∑ j : Fin N,π.rule.reachProbability (P.appendZeros N) π.seedLaw (Fin.natAdd n j))/(N:ℝ))=
      A*(p:ℝ)*(∑ j : Fin N,π.rule.reachProbability (P.appendZeros N) π.seedLaw (Fin.natAdd n j)) := by
    dsimp only [d]
    field_simp [hNr]
  rw [he] at hcoef
  have hraw := appendJackpots_expectedReward_upper P N p π hH hA hbound
  rw [π.scalarObjective_eq (P.appendZeros N) (P.appendZeros_integrable_maximum N hP)]
  have herr : d*(20/Real.sqrt (N:ℝ))=20*d/Real.sqrt (N:ℝ) := by ring
  rw [mul_add,herr] at hcoef
  dsimp only [d] at hcoef
  linarith only [hraw,hcoef]

end ProphetSecretary.Model.MultiJackpot

namespace ProphetSecretary.Model
open MultiJackpot
variable {n N k : ℕ}

/-- Finite quantitative form of `lem:jackpot-comparison`, before choosing
`A=β/(N p)`. Its training error includes every potential adaptive request. -/
theorem Learner.appendJackpots_expectedReward_le_removed_scalar
    (L : Learner (n+N) k) (P : Instance n) (hN : 0<N) (p : unitInterval)
    {H A : ℝ} (hH : 0≤H) (hA : 0≤A) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤H) :
    L.expectedReward (P.appendJackpots N p A hA)≤
      (L.removeZeros.randomizedPolicy P).scalarObjective P 1 (A*N*(p:ℝ))+
      20*(A*N*(p:ℝ))/Real.sqrt (N:ℝ)+H*N*(p:ℝ)+A*(N:ℝ)^2*(p:ℝ)^2+
      2*(H+A*N*(p:ℝ))*((N:ℝ)*k*(p:ℝ)) := by
  let J := P.appendJackpots N p A hA
  let Z := P.appendZeros N
  let d := A*N*(p:ℝ)
  let F := fun q : Reservoir (n+N) k × L.Seed =>
    (L.frozenRandomizedPolicy q.1 q.2).scalarObjective Z 1 d
  have hd : 0≤d := mul_nonneg (mul_nonneg hA (Nat.cast_nonneg N)) p.2.1
  have hP := P.integrable_maximum_of_bounded hbound
  have hZ := P.appendZeros_integrable_maximum N hP
  have hF : Measurable F := L.measurable_frozenScalarObjective Z hZ measurable_const measurable_const
  have hBound (q) : |F q|≤H+d := by
    let ρ := L.frozenRandomizedPolicy q.1 q.2
    have h0 : 0≤F q := ρ.scalarObjective_nonnegative Z hZ zero_le_one hd
    have h1 := ρ.scalarObjective_le_benchmark Z hZ zero_le_one hd
    have hM : Z.expectedMaximum≤H := by
      rw [Instance.appendZeros_expectedMaximum]
      exact P.expectedMaximum_le_of_bounded hH hbound
    simp only [one_mul] at h1
    rw [abs_of_nonneg h0]
    exact h1.trans (add_le_add hM le_rfl)
  have hTrain := ProphetSecretary.Probability.appendedTraining_integral_difference_le P L.seedLaw p A hA F hF
    (add_nonneg hH hd) hBound
  rw [L.integral_frozenScalarObjective Z hZ ((J.reservoirLaw k).prod L.seedLaw),
    L.integral_frozenScalarObjective Z hZ ((Z.reservoirLaw k).prod L.seedLaw)] at hTrain
  have hOnline := appendJackpots_expectedReward_le_zero_scalar P hN p (L.randomizedPolicy J) hH hA hbound
  have hSim := L.removeZeros_scalarObjective P hP (w:=1) (c:=d) hd
  have hTr := (abs_le.mp hTrain).2
  change (L.randomizedPolicy J).scalarObjective Z 1 d-
    (L.randomizedPolicy Z).scalarObjective Z 1 d≤2*(H+d)*((N:ℝ)*k*(p:ℝ)) at hTr
  change (L.randomizedPolicy J).expectedReward J≤_
  change (L.randomizedPolicy J).expectedReward J≤_ at hOnline
  change (L.randomizedPolicy Z).scalarObjective Z 1 d≤_ at hSim
  change (L.randomizedPolicy J).expectedReward J≤
    (L.removeZeros.randomizedPolicy P).scalarObjective P 1 d+
      20*d/Real.sqrt (N:ℝ)+H*N*(p:ℝ)+A*(N:ℝ)^2*(p:ℝ)^2+2*(H+d)*((N:ℝ)*k*(p:ℝ))
  linarith only [hOnline,hTr,hSim]

/-- Paper label `lem:jackpot-comparison`. The error after `20 β / √N`
is linear in `p`, uniformly over every adaptive rule with the hard budget `k`. -/
theorem Learner.rareJackpot_comparison (L : Learner (n+N) k) (P : Instance n)
    (hN : 0<N) {H β : ℝ} (hH : 0≤H) (hβ : 0<β)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤H) (p : unitInterval) (hp : 0<(p:ℝ)) :
    let A := β/((N:ℝ)*(p:ℝ))
    let hA : 0≤A := div_nonneg hβ.le (mul_nonneg (Nat.cast_nonneg N) p.2.1)
    L.expectedReward (P.appendJackpots N p A hA)≤
      (L.removeZeros.randomizedPolicy P).scalarObjective P 1 β+20*β/Real.sqrt (N:ℝ)+
        (H+β+2*(H+β)*(k:ℝ))*(N:ℝ)*(p:ℝ) := by
  let A := β/((N:ℝ)*(p:ℝ))
  have hA : 0≤A := div_nonneg hβ.le (mul_nonneg (Nat.cast_nonneg N) p.2.1)
  have hNr : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd : A*(N:ℝ)*(p:ℝ)=β := by dsimp only [A]; field_simp [hNr,hp.ne']
  have hPair : A*(N:ℝ)^2*(p:ℝ)^2=β*(N:ℝ)*(p:ℝ) := by
    dsimp only [A]
    field_simp [hNr,hp.ne']
  have h := Learner.appendJackpots_expectedReward_le_removed_scalar L P hN p hH hA hbound
  rw [hd,hPair] at h
  dsimp only
  nlinarith only [h]

end ProphetSecretary.Model
