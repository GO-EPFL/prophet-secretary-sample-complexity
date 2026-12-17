import ProphetSecretary.Model.OuterNormalizedLift

/-!
# Lifting a guarantee stated in normalized cap units

Scaling transports the policy, reach probabilities and cap acceptance.
The cap lifting identity restores all excess above the cap.
-/

open MeasureTheory Set Filter
open scoped Classical NNReal
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

/-- `upouter:lift-conclusion` after the bounded learner's normalization by H. -/
theorem RandomizedPolicy.normalized_cap_pullback_reward_guarantee (π : RandomizedPolicy n)
    (P : Instance n) (H : ℝ≥0) (hH : (0:ℝ)<H) (hP : Integrable Instance.maximum P.valuesLaw)
    (hAcc : ∀ᵐ ω : π.World ∂((P.cap H).scale (1/(H:ℝ)) (by positivity)).worldLaw π.seedLaw,
      π.rule.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1)
    {rho Delta : ℝ} (hrho : 0≤rho)
    (hR : rho*((P.cap H).scale (1/(H:ℝ)) (by positivity)).expectedMaximum-Delta≤
      π.expectedReward ((P.cap H).scale (1/(H:ℝ)) (by positivity)))
    (hq : ∀ i, rho≤π.rule.reachProbability ((P.cap H).scale (1/(H:ℝ)) (by positivity)) π.seedLaw i) :
    rho*P.expectedMaximum-(H:ℝ)*Delta≤
      ((π.pullbackValues ((1/(H:ℝ))*·) (measurable_valueScale (1/(H:ℝ)))).pullbackValues (capValue H) (measurable_capValue H)).expectedReward P := by
  let W := P.cap H
  let σ := π.pullbackValues ((1/(H:ℝ))*·) (measurable_valueScale (1/(H:ℝ)))
  have hAc : ∀ᵐ ω : σ.World ∂W.worldLaw σ.seedLaw, σ.rule.AcceptsReachedCap H ω.2.2 ω.1 ω.2.1 := by
    have hMP := W.scaleWorld_measurePreserving (1/(H:ℝ)) (show (0:ℝ)≤1/(H:ℝ) by positivity) π.seedLaw
    filter_upwards [hMP.quasiMeasurePreserving.ae hAcc] with ω hω
    exact π.rule.acceptsReachedCap_inverseScale H hH ω.2.2 ω.1 ω.2.1 hω
  have hRs := π.expectedReward_scale W (1/(H:ℝ)) (by positivity)
  have hMs := W.scale_expectedMaximum (1/(H:ℝ)) (by positivity)
  have hNorm : rho*((1/(H:ℝ))*W.expectedMaximum)-Delta≤(1/(H:ℝ))*σ.expectedReward W := by
    simpa only [W,σ,hRs,hMs] using hR
  have hMul := mul_le_mul_of_nonneg_left hNorm hH.le
  have hLeft : (H:ℝ)*(rho*((1/(H:ℝ))*W.expectedMaximum)-Delta)=rho*W.expectedMaximum-(H:ℝ)*Delta := by
    field_simp [ne_of_gt hH]
  have hRight : (H:ℝ)*((1/(H:ℝ))*σ.expectedReward W)=σ.expectedReward W := by field_simp
  rw [hLeft,hRight] at hMul
  have hReach (i : Fin n) : rho≤σ.rule.reachProbability W σ.seedLaw i := by
    change rho≤(π.rule.pullbackValues ((1/(H:ℝ))*·)).reachProbability W π.seedLaw i
    rw [Policy.reachProbability_scale_pullback π.rule π.measurable_rule W (1/(H:ℝ)) (by positivity) π.seedLaw i]
    exact hq i
  exact σ.cap_pullback_reward_guarantee P H hP hAc hrho hMul hReach

end ProphetSecretary.Model
