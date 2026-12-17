import ProphetSecretary.Statistics.PrefixComparison
import ProphetSecretary.Statistics.PremiumMean
import ProphetSecretary.Model.MarginalResidual
import ProphetSecretary.Model.LawThresholdVariation

/-!
# Relative continuation variation under centered likelihood tilts

The fixed base continuation supplies the transition premiums. Their complete-clock
sum has mean equal to the waiting premium, so the value perturbation is relative
to the base value above the always-wait payoff.
-/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Model

open ProphetSecretary.Probability

variable {n : ℕ}

lemma positivePremium_tilt_difference_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (h : ℝ → ℝ) (hh : Measurable h)
    (hb : ∀ᵐ x ∂μ, |h x| ≤ 1) {t : ℝ} (ht : |t| ≤ 1 / 4) (w v : ℝ) :
    |positivePremium (tiltLaw μ h t) w v - positivePremium μ w v| ≤
      |t| * positivePremium μ w v := by
  rw [positivePremium_tiltLaw μ hμ h hh hb ht]
  simp only [add_sub_cancel_left, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  have hf := integrable_positivePart μ hμ w v
  have hi := hf.bdd_mul hh.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae hi.abs hf
  filter_upwards [hb] with x hx
  rw [abs_mul, show |max (w * x - v) 0| = max (w * x - v) 0 from abs_of_nonneg (le_max_right _ _)]
  exact mul_le_of_le_one_left (le_max_right _ _) hx

/-- Relative value transport for every finite nonnegative integrable instance. -/
theorem Instance.optimalScalarValue_tilt_relative (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i, Measurable (h i))
    (hb : ∀ i, ∀ᵐ x ∂P.law i, |h i x| ≤ 1)
    (hm : ∀ i, ∫ x, h i x ∂P.law i = 0)
    {w c t : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (ht : |t| ≤ 1 / 4)
    (hT : Integrable Instance.maximum (P.likelihoodWidePath h hh hb hm t).valuesLaw) :
    |optimalScalarValue (P.likelihoodWidePath h hh hb hm t) w c -
      optimalScalarValue P w c| ≤ |t| * (optimalScalarValue P w c - c) := by
  let T := P.likelihoodWidePath h hh hb hm t
  have hres (u : Fin n → ℝ) (i : Fin n) :
      |P.transitionResidual T w c u i| ≤ |t| * P.clockPremium w c u i := by
    change |positivePremium (P.law i) w _ - positivePremium (T.law i) w _| ≤ _
    rw [abs_sub_comm]
    have hlaw : T.law i = tiltLaw (P.law i) (h i) t := by
      dsimp [T]
      rw [P.likelihoodWidePath_of_mem h hh hb hm (ht.trans (by norm_num))]
      rfl
    rw [hlaw]
    exact positivePremium_tilt_difference_le (P.law i) (P.integrable_maximum_iff.mp hP i)
      (h i) (hh i) (hb i) ht w _
  have henv (u : Fin n → ℝ) : P.residualPrefixEnvelope T w c u ≤
      |t| * P.unstoppedPremium w c u := by
    apply (ProphetSecretary.Statistics.prefixEnvelope_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, |t| * P.clockPremium w c u i := Finset.sum_le_sum (fun i _ => hres u i)
      _ = _ := by simp only [Instance.unstoppedPremium, Finset.mul_sum]
  have hiPrem : Integrable (P.unstoppedPremium w c) (Instance.clocksLaw n) := by
    simpa using P.integrable_unstoppedPremium_pow hP hw hc 1
  calc
    _ = |optimalScalarValue P w c - optimalScalarValue T w c| := abs_sub_comm _ _
    _ ≤ P.expectedResidualPrefixEnvelope T w c :=
      P.abs_value_difference_le_residualPrefix T hP hT hw hc
    _ ≤ ∫ u, |t| * P.unstoppedPremium w c u ∂Instance.clocksLaw n :=
      integral_mono (P.integrable_residualPrefixEnvelope T hP hT hw hc)
        (hiPrem.const_mul _) henv
    _ = _ := by rw [integral_const_mul, P.integral_unstoppedPremium hP hw hc]

end ProphetSecretary.Model
