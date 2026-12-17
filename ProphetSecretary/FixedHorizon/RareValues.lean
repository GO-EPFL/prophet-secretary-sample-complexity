import ProphetSecretary.FixedHorizon.Benchmark
import ProphetSecretary.Reach.RobustFinite
import ProphetSecretary.Reach.RareReach

/-! # From a fixed number of rare identities to a full-information bound

The average reach term below is evaluated before any empirical clock estimate.
The comparison is uniform over all policies, including policies that vary with
the probability of a rare value.
-/
open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

variable {n N : ℕ}

noncomputable def extraReach (P : Instance n) (π : RandomizedPolicy (n+N)) : ℝ :=
  (∑ j : Fin N, π.rule.reachProbability (P.appendZeros N) π.seedLaw (Fin.natAdd n j)) / N

/-- Fixed-length version of the rare-value comparison, with an arbitrary
uniform bound on the weighted payoff in the zero experiment. -/
theorem horizon_le_rare_comparison (P : Instance n) (hN : 0 < N)
    {H z B : ℝ} (hH : 0 ≤ H) (hz : 0 < z)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
    (hzero : ∀ π : RandomizedPolicy (n+N),
       π.expectedReward (P.appendZeros N) + z * extraReach P π ≤ B) :
    horizonRatio (n+N) * (P.expectedMaximum + z) ≤ B := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsize : 0 < n+N := by omega
  have hρ := optimalCompetitiveRatio_nonnegative.trans (global_le_horizon hsize)
  apply reach_of_arbitrarily_small_jackpot_error
    (K := 2*(H+z)*(N:ℝ)) (by positivity)
  intro p hp hp1
  let pp : unitInterval := ⟨p, hp.le, hp1⟩
  let A : ℝ := z / ((N : ℝ)*p)
  have hA : 0 ≤ A := by unfold A; positivity
  let Q := P.appendJackpots N pp A hA
  have hQ := P.appendJackpots_integrable_maximum N pp hA hH hcap
  have hratio : horizonRatio (n+N) * Q.expectedMaximum ≤ optimalScalarValue Q 1 0 := by
    by_cases hpos : 0 < Q.expectedMaximum
    · exact (le_div_iff₀ hpos).mp (ratio_le_instance Q ⟨hQ,hpos⟩)
    · rw [le_antisymm (le_of_not_gt hpos) Q.expectedMaximum_nonnegative, mul_zero]
      exact optimalScalarValue_nonnegative Q hQ zero_le_one le_rfl
  let err := (H+z)*N*p
  have hfix : A * N * (pp : ℝ) = z := by dsimp [A,pp]; field_simp
  have herr : H*N*(pp:ℝ) + A*(N:ℝ)^2*(pp:ℝ)^2 = err := by
    dsimp [A, pp, err]
    field_simp
  have hlower : P.expectedMaximum + z - err ≤ Q.expectedMaximum := by
    have h := MultiJackpot.appendJackpots_expectedMaximum_lower P N pp hH hA hcap
    rw [hfix] at h
    unfold Q
    linarith only [h,herr]
  have hupper : optimalScalarValue Q 1 0 ≤ B + err := by
    apply csSup_le (scalarValues_nonempty Q 1 0)
    rintro _ ⟨π, rfl⟩
    rw [π.scalarObjective_eq Q hQ, one_mul, zero_mul, add_zero]
    have hu := MultiJackpot.appendJackpots_expectedReward_upper P N pp π hH hA hcap
    have hcoef : A*(pp:ℝ) = z/(N:ℝ) := by dsimp [A,pp]; field_simp
    rw [hcoef] at hu
    have hb := hzero π
    unfold extraReach at hb
    rw [← mul_div_assoc, mul_comm z, mul_div_assoc, mul_comm _ (z / (N:ℝ))] at hb
    unfold Q
    nlinarith only [hu,herr,hb]
  have hchain := (mul_le_mul_of_nonneg_left hlower hρ).trans (hratio.trans hupper)
  have hc := mul_le_mul_of_nonneg_right (horizon_le_one hsize) (show 0 ≤ err by unfold err; positivity)
  dsimp [err] at hc hchain
  nlinarith only [hc,hchain]

/-- The cost allowed for observing the clocks can be charged to scalar
regret before taking the supremum over full-information algorithms. -/
theorem horizon_gap_of_discrepancy (P : Instance n) (hN : 0 < N)
    {z K : ℝ} (hz : 0 < z) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hD : ∀ π : RandomizedPolicy (n+N),
      z * (extraReach P π - π.simulateZeros.expectedDuration P) ≤
        (optimalScalarValue P 1 z - π.simulateZeros.scalarObjective P 1 z) / 2 + K/N) :
    horizonRatio (n+N) - optimalCompetitiveRatio ≤
      (scalarGap P 1 z + K/N)/(P.expectedMaximum + z) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have hzero (π : RandomizedPolicy (n+N)) :
      π.expectedReward (P.appendZeros N) + z * extraReach P π ≤ optimalScalarValue P 1 z + K/N := by
    have h := hD π
    have hs := scalarObjective_le_optimal π.simulateZeros P hP zero_le_one hz.le
    have he := π.simulateZeros.scalarObjective_eq P hP 1 z
    rw [π.simulateZeros_expectedReward] at he
    linarith only [hs,he,h]
  have hx := horizon_le_rare_comparison P hN zero_le_one hz hcap hzero
  apply (le_div_iff₀ (add_pos_of_nonneg_of_pos P.expectedMaximum_nonnegative hz)).mpr
  unfold scalarGap
  nlinarith only [hx]

end ProphetSecretary.FixedHorizon
