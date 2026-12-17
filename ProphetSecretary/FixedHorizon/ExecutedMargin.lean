import ProphetSecretary.FixedHorizon.TrialPayoffs
import ProphetSecretary.FixedHorizon.ValidationConditioning

/-! # Reward and reach of the executed learner under the actual product law -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration Validation

noncomputable section
variable {n m J : ℕ} [NeZero n] [NeZero m] {T S : Type} [MeasurableSpace T] [MeasurableSpace S]

variable (P : Instance n) (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1)
  (hM : P.expectedMaximum ≤ 1/64) (hm : 2 ≤ m) (hcount : P.positiveCount ≤ 2*Real.log (m:ℝ))
  (ν : Measure T) (ξ : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {lo d p shift : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hd : 0 ≤ d) (hd' : d ≤ lo/8)
  (hp : p ∈ Icc (0:ℝ) 1) (hs : shift ∈ Ico (0:ℝ) (1/2)) (s width : ℝ)
  (f : DiscreteTargetEstimator n m T)
  (hf : Measurable (fun p : Reservoir n m × (ℝ × T) => f p.1 p.2.1 p.2.2))
  (u : ContinuationEstimator n m S)
  (hu : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × S))) =>
    u p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  (hJ : 0 < J) (hsize : (m:ℝ)*n*(1/4-lo) ≤ J)
  (hfC : TargetConfidence P ν lo J f)
  (huC : ∀ q : Reservoir n m, (∀ i l,q i l ∈ Icc (0:ℝ) 1) → confidence ξ lo u J q)

local notation "F" => Runtime.family (J:=J) lo d s width p u
local notation "y" => shiftedTarget (J:=J) lo shift f
local notation "Ξ" => Runtime.runLaw (n:=n) (J:=J) ξ

local notation "Λ" => Measure.prod (bank ν J) (auxLaw P Ξ m)
local notation "A" => Validation.learner F y (Runtime.family_measurable lo d s width p u hu)
  (shifted_measurable lo shift f hf) (bank ν J) Ξ

include hc hM hm hcount hlo hl hd hd' hp hf hu hJ hsize hfC huC hs in
set_option maxHeartbeats 2000000 in
theorem executed_margin {μ κ M c S₀ η D K L C a : ℝ}
    (hμ : 0 < μ) (hmin : μ ≤ P.expectedMaximum)
    (hκ : 0 < κ) (hD : 0 < D) (hK : 0 < K) (hdpos : 0 < d)
    (hwidth : 8 ≤ width) (heq : width = 8*M*root n)
    (hcost : CostControl lo μ S₀ D K L (stepError lo) C)
    (hscale : ScaleConclusion m n lo μ κ S₀ η C c d p shift a)
    (hresp : Response lo S₀ μ κ s M c d P Λ m)
    (hleft : lo ≤ μ/2*normalizedScalarGap P (normalizedCoefficient lo))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Icc lo (1/4:ℝ))
    (hgeom : ∀ z ∈ Icc lo (1/4:ℝ), (z-z₀)^2 ≤
      D*(if P.totalFirstMoment≤S₀ then 1 else 1+P.positiveCount)*
        normalizedScalarGap P (normalizedCoefficient z))
    (hfloor : S₀<P.totalFirstMoment → ∀ z ∈ Icc lo (1/4:ℝ),
      η/(1+P.positiveCount) < normalizedScalarGap P (normalizedCoefficient z))
    (hlocal : P.totalFirstMoment ≤ S₀ → ∀ z ∈ Icc lo (1/4:ℝ), ∀ v ∈ Icc lo (1/4:ℝ),
      (v-z)^2 ≤ K*(scalarGap P 1 z+scalarGap P 1 v))
    (hH : lo/400*(P.intervalScalarRatio lo (1/4)-optimalCompetitiveRatio)-L/m ≤
      (∫ x,empiricalTarget lo (1/4) x ∂P.trainingCoordinateLaw m)-optimalCompetitiveRatio) :
    optimalCompetitiveRatio*P.expectedMaximum+a/n ≤ (A).expectedReward P ∧
      ∀ i, optimalCompetitiveRatio+a/n ≤ (A).reachProbability P i := by
  have hP := P.integrable_maximum_of_bounded hc
  obtain ⟨z,hz,hzmin,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hl
  have hdata := numerical_data P hc hM hm hcount ν ξ hlo hl hd hd' hp hs s width f hf u hu hJ
    hsize hfC huC hz hzmin
  have hpay := trial_payoffs P hc hM hm hcount ν ξ hlo hl hd hd' hp hs s width f hf u hu hJ
    hsize hfC huC
  have hF := Runtime.family_measurable (J:=J) lo d s width p u hu
  have ht := shifted_measurable (J:=J) lo shift f hf
  have hfinal (i : Fin n) :
      optimalCompetitiveRatio*P.expectedMaximum+a/n ≤ (A).expectedReward P ∧
        optimalCompetitiveRatio+a/n ≤ (A).reachProbability P i := by
    rw [learner_reward P (bank ν J) Ξ F y hF ht hP,learner_reach P (bank ν J) Ξ F y hF ht i]
    have hreach := hpay.2 i
    have hx := reach_integrable P (bank ν J) Ξ F y hF ht i
    have hw := hwidth.trans_eq heq
    refine numerical_margin P Λ hc hM hcount hμ hmin hlo hl hκ hD hK hdpos hd' hw hp.1 hs.1
      hcost hscale hresp hleft hz₀ hgeom hfloor hlocal hdata ?_ hpay.1 i hx ?_
    · linarith only [hH]
    · rw [← heq]
      exact hreach
  exact ⟨(hfinal ⟨0,NeZero.pos n⟩).1, fun i => (hfinal i).2⟩

end
end ProphetSecretary.FixedHorizon
