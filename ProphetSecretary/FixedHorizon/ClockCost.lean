import ProphetSecretary.FixedHorizon.TrainingRegret
import ProphetSecretary.FixedHorizon.ClockTilt
import ProphetSecretary.Probability.WideLikelihoodPath
import ProphetSecretary.Model.IntervalScalarRatio

/-! # The part of the cost of the extra clocks paid by regret

The comparison is at the unperturbed instance. The samples, the policy's
seed and the extra clocks have the distribution used by the actual learner.
-/
open MeasureTheory Set Filter
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n N k : ℕ}

lemma tilt_cost {N : ℕ} (hN : 0 < N) {θ i I : ℝ} (hi : 0 ≤ i) (hiI : i ≤ I) :
    (20 / Real.sqrt (N:ℝ)) * (|θ| * Real.sqrt i + 2 * θ^2 * i) ≤
      10/(N:ℝ) + 50*I*θ^2 := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 1 ≤ Real.sqrt (N:ℝ) := Real.one_le_sqrt.mpr h1
  have ha := two_mul_le_add_sq (1 / Real.sqrt (N:ℝ)) (|θ| * Real.sqrt i)
  rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, sq_abs, Real.sq_sqrt hi] at ha
  have hb := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le zero_lt_one h2)
    (show 0 ≤ θ^2*i by positivity)
  rw [div_one] at hb
  rw [show 20 / Real.sqrt (N:ℝ) = 20 * (1 / Real.sqrt (N:ℝ)) by ring,
    show 10 / (N:ℝ) = 10 * (1/(N:ℝ)) by ring]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hiI (sq_nonneg θ)]

def ClockControl (P : Instance n) (N : ℕ) (w K : ℝ) : Prop :=
  ∀ π : RandomizedPolicy (n+N),
    (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw) ≤
      (optimalScalarValue P w (1-w) - π.simulateZeros.scalarObjective P w (1-w))/4 + K/N

theorem clockControl_of_unnormalized (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w K : ℝ} (hw : w ∈ Icc (1/8:ℝ) (7/8))
    (hD : ∀ π : RandomizedPolicy (n+N),
      (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw) ≤
        (optimalScalarValue P 1 ((1-w)/w) -
          π.simulateZeros.scalarObjective P 1 ((1-w)/w))/32 + K/N) :
    ClockControl P N w K := by
  intro π
  have hw0 : 0 < w := by linarith only [hw.1]
  have hz := div_nonneg (show 0 ≤ 1-w by linarith only [hw.2]) hw0.le
  have he : w * ((1-w)/w) = 1-w := by field_simp
  have hv := optimalScalarValue_smul P hP hw0.le zero_le_one hz
  have hs := π.simulateZeros.scalarObjective_smul P hP w 1 ((1-w)/w)
  rw [mul_one,he] at hv hs
  rw [hv,hs]
  have hr := scalarObjective_le_optimal π.simulateZeros P hP zero_le_one hz
  linarith only [hD π, mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hr)]

theorem clock_control_transfer (L : Learner (n+N) k) (P : Instance n) (hN : 0 < N)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {ε w c K I : ℝ} (hL : L.Guarantees (optimalCompetitiveRatio-ε)) (hε : 0 ≤ ε)
    (hw : w ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hK : 0 ≤ K) (hD : ClockControl P N w K)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |g i x| ≤ 1)
    (hm : ∀ i, ∫ x, g i x ∂P.law i = 0) (hI : information P.law g ≤ I)
    {θ : ℝ} (hθ : |θ| ≤ 1/4) :
    let R := P.likelihoodWidePath g hg hb hm θ;
    -2*ε - (K+10)/N - 50*I*θ^2 ≤
      (L.removeZeros.randomizedPolicy R).scalarObjective R w c -
        optimalCompetitiveRatio*(w*R.expectedMaximum+c) +
        (∫ d, optimalScalarValue P w (1-w) -
          (L.removeZeros.frozenRandomizedPolicy d.1 d.2).scalarObjective P w (1-w)
          ∂(R.reservoirLaw k).prod L.removeZeros.seedLaw)/4 := by
  let R := P.likelihoodWidePath g hg hb hm θ
  let π := L.randomizedPolicy (R.appendZeros N)
  have hR : ∀ i, ∀ᵐ x ∂R.law i, x ≤ 1 := P.likelihoodWidePath_bounded g hg hb hm θ hcap
  have hP := P.integrable_maximum_of_bounded hcap
  have ht : |(∫ ω, simulatedClockError π ω ∂R.worldLaw π.simulateZeros.seedLaw) -
      (∫ ω, simulatedClockError π ω ∂P.worldLaw π.simulateZeros.seedLaw)| ≤
      10/(N:ℝ) + 50*I*θ^2 := by
    unfold R
    rw [P.likelihoodWidePath_eq_quarter g hg hb hm hθ, P.likelihoodPath_of_mem g hg hb hm hθ]
    exact (clockBias_tilt P π hN g hg hb hm hθ).trans (tilt_cost hN (information_nonnegative _ _) hI)
  have hguar := learner_clock_transfer L R hN zero_le_one hR hL hw.1 hc.1
  have hbench := mul_le_mul_of_nonneg_left
    (show w*R.expectedMaximum+c ≤ 2 from by
      linarith only [mul_le_mul_of_nonneg_left (R.expectedMaximum_le_of_bounded zero_le_one hR)
        hw.1, hw.2,hc.2]) hε
  have hreg := scalarObjective_le_optimal π.simulateZeros P hP hw.1 (sub_nonneg.mpr hw.2)
  have hi := (information_nonnegative P.law g).trans hI
  have hcost := mul_le_mul_of_nonneg_left (add_le_add (hD π) (abs_le.mp ht).2) hc.1
  have hx := mul_le_of_le_one_left (add_nonneg
    (add_nonneg (div_nonneg (sub_nonneg.mpr hreg) (by norm_num : (0:ℝ) ≤ 4)) (div_nonneg hK (Nat.cast_nonneg N)))
    (show 0 ≤ 10/(N:ℝ) + 50*I*θ^2 by positivity)) hc.2
  dsimp only
  rw [simulated_training_regret L P R hP, add_div K]
  dsimp only at hguar
  dsimp only [π] at hcost hx
  linarith only [hguar, hbench, hcost, hx]

end ProphetSecretary.FixedHorizon
