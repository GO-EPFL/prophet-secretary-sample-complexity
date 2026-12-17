import ProphetSecretary.Statistics.SharedPilotInputLaw
import ProphetSecretary.Model.OuterTaggedPolicy

/-!
# Restoring reward after a fixed shared pilot

The bounded learner's additive reward error becomes a relative error
using the positive lower bound on the normalized expected maximum.
The same relative reach guarantee restores the unbounded excess.
-/

open MeasureTheory Set
open scoped Classical NNReal

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model
variable {n m : ℕ}

noncomputable def fixedNormalizedResponse (P : Instance n) (t : ℝ × ℝ) (H : ℝ≥0)
    (L : Learner n (2*m)) : RandomizedPolicy n :=
  L.randomizedPolicy (transformedInstance P t H)

noncomputable def fixedLiftedResponse (P : Instance n) (t : ℝ × ℝ) (H : ℝ≥0)
    (L : Learner n (2*m)) : RandomizedPolicy n :=
  ((fixedNormalizedResponse P t H L).pullbackValues ((1/(H:ℝ))*·)
    (measurable_valueScale (1/(H:ℝ)))).pullbackValues (capValue H) (measurable_capValue H)

/-- For a fixed cap and cutoff, matching reward/reach on normalized
values recovers the same relative guarantee on the retained instance. -/
theorem fixedLiftedResponse_reward (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ × ℝ) (H : ℝ≥0) (hH : (0:ℝ)<H) (L : Learner n (2*m))
    {rho : ℝ} (hrho : 0≤rho)
    (hAcc : ∀ᵐ ω : (fixedNormalizedResponse P t H L).World
      ∂(transformedInstance P t H).worldLaw (fixedNormalizedResponse P t H L).seedLaw,
      (fixedNormalizedResponse P t H L).rule.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1)
    (hR : rho*(transformedInstance P t H).expectedMaximum≤L.expectedReward (transformedInstance P t H))
    (hq : ∀ i, rho≤L.reachProbability (transformedInstance P t H) i) :
    rho*(P.retainedAtTag t).expectedMaximum≤(fixedLiftedResponse P t H L).expectedReward (P.retainedAtTag t) := by
  let π := fixedNormalizedResponse P t H L
  have he := transformedInstance_eq_scale_cap P t H hH
  have hAcc' : ∀ᵐ ω : π.World
      ∂(((P.retainedAtTag t).cap H).scale (1/(H:ℝ)) (by positivity)).worldLaw π.seedLaw,
      π.rule.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1 := by rw [←he]; exact hAcc
  have hR' : rho*(((P.retainedAtTag t).cap H).scale (1/(H:ℝ)) (by positivity)).expectedMaximum-0≤
      π.expectedReward (((P.retainedAtTag t).cap H).scale (1/(H:ℝ)) (by positivity)) := by
    rw [←he,sub_zero]
    exact hR
  have hq' (i : Fin n) : rho≤π.rule.reachProbability
      (((P.retainedAtTag t).cap H).scale (1/(H:ℝ)) (by positivity)) π.seedLaw i := by
    rw [←he]
    exact hq i
  simpa only [mul_zero,sub_zero,π,fixedLiftedResponse] using π.normalized_cap_pullback_reward_guarantee
    (P.retainedAtTag t) H hH (P.retainedAtTag_integrable_maximum hP t) hAcc' hrho hR' hq'

/-- `upouter:lift` transfers the same relative guarantee to original
values while the rule uses independently tagged retained observations. -/
theorem fixedTaggedResponse_reward (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ × ℝ) (H : ℝ≥0) (hH : (0:ℝ)<H) (L : Learner n (2*m))
    {rho : ℝ} (hrho : 0≤rho)
    (hAcc : ∀ᵐ ω : (fixedNormalizedResponse P t H L).World
      ∂(transformedInstance P t H).worldLaw (fixedNormalizedResponse P t H L).seedLaw,
      (fixedNormalizedResponse P t H L).rule.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1)
    (hR : rho*(transformedInstance P t H).expectedMaximum≤L.expectedReward (transformedInstance P t H))
    (hq : ∀ i, rho≤L.reachProbability (transformedInstance P t H) i) :
    rho*(P.retainedAtTag t).expectedMaximum≤
      ((fixedLiftedResponse P t H L).taggedRetainedPullback t).expectedReward P :=
  (fixedLiftedResponse_reward P hP t H hH L hrho hAcc hR hq).trans
    ((fixedLiftedResponse P t H L).taggedRetainedPullback_expectedReward_ge P hP t)

/-- Exact conversion of the bounded additive deficits at a positive scale. -/
theorem positivePilot_reward_of_bounded_guarantees
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ × ℝ) (B : ℝ≥0) (hB : (0:ℝ)<B) (L : Learner n (2*m))
    {C K : ℝ} (hK : 0≤K) (hρ : 0≤C-65536*K/(m:ℝ))
    (hMean : 1/65536≤(transformedInstance P t (Instance.sharedPilotCap B)).expectedMaximum ∧
      (transformedInstance P t (Instance.sharedPilotCap B)).expectedMaximum≤1/64)
    (hCount : (transformedInstance P t (Instance.sharedPilotCap B)).positiveCount≤2*Real.log (m:ℝ))
    (hBounded : ∀ Q : Instance n,
      (1/65536≤Q.expectedMaximum ∧ Q.expectedMaximum≤1/64) → Q.positiveCount≤2*Real.log (m:ℝ) →
      (∀ i, ∀ᵐ x ∂Q.law i, x≤1) →
      (∀ᵐ ω : (L.randomizedPolicy Q).World ∂Q.worldLaw (L.randomizedPolicy Q).seedLaw,
        L.policy.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1) ∧
      (C*Q.expectedMaximum-K/(m:ℝ)≤L.expectedReward Q) ∧
      (∀ i, C-K/(m:ℝ)≤L.reachProbability Q i)) :
    (C-65536*K/(m:ℝ))*(P.retainedAtTag t).expectedMaximum≤
      ((fixedLiftedResponse P t (Instance.sharedPilotCap B) L).taggedRetainedPullback t).expectedReward P := by
  let H := Instance.sharedPilotCap B
  have hH : (0:ℝ)<H := by change 0<128*(B:ℝ); positivity
  let Q := transformedInstance P t H
  have hBound := hBounded Q hMean hCount (transformedInstance_bounded P t H)
  have hk : 0≤K/(m:ℝ) := div_nonneg hK (Nat.cast_nonneg m)
  have hMult : K/(m:ℝ)≤(65536*K/(m:ℝ))*Q.expectedMaximum := by
    have h := mul_le_mul_of_nonneg_left hMean.1 hk
    change K/(m:ℝ)*(1/65536)≤K/(m:ℝ)*Q.expectedMaximum at h
    calc
      K/(m:ℝ)=65536*(K/(m:ℝ)*(1/65536)) := by ring
      _≤65536*(K/(m:ℝ)*Q.expectedMaximum) := mul_le_mul_of_nonneg_left h (by norm_num)
      _=_ := by ring
  have hR : (C-65536*K/(m:ℝ))*Q.expectedMaximum≤L.expectedReward Q := by
    nlinarith only [hMult,hBound.2.1]
  have hq (i : Fin n) : C-65536*K/(m:ℝ)≤L.reachProbability Q i := by
    have h := hBound.2.2 i
    have hScale : K/(m:ℝ)≤65536*K/(m:ℝ) := by
      rw [show 65536*K/(m:ℝ)=65536*(K/(m:ℝ)) by ring]
      nlinarith only [hk]
    linarith only [h,hScale]
  exact fixedTaggedResponse_reward P hP t H hH L hρ hBound.1 hR hq

end ProphetSecretary.Statistics.SharedPilot
