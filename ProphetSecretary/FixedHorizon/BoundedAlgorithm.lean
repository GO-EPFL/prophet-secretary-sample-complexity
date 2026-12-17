import ProphetSecretary.FixedHorizon.ExecutedMargin
import ProphetSecretary.FixedHorizon.Scale
import ProphetSecretary.FixedHorizon.RuntimeProgram

/-! # A single numerical learner with a positive bounded-instance margin -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Statistics.SharedPilot

noncomputable section
def floorMean : ℝ := 1/65536
def leftEnd := discreteLowerCoefficient floorMean

lemma left_range : leftEnd ∈ Ioo (0:ℝ) (1/4) :=
  discreteLowerCoefficient_bounds boundedMeanFloor_positive boundedMeanFloor_lt_upper.le

variable {n m : ℕ} [NeZero n] [NeZero m]

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem bounded_algorithm (hm : 2 ≤ m) (hJ : 0 < m*n)
    {κ s M c S₀ η D K L C d p shift a : ℝ}
    (hκ : 0 < κ) (hD : 0 < D) (hK : 0 < K)
    (hd : 0 < d) (hd' : d ≤ leftEnd/8) (hM : 1 ≤ M) (hp : p ∈ Icc (0:ℝ) 1)
    (hs : shift ∈ Ico (0:ℝ) (1/2))
    (hcost : CostControl leftEnd floorMean S₀ D K L (stepError leftEnd) C)
    (hscale : ScaleConclusion m n leftEnd floorMean κ S₀ η C c d p shift a)
    (hgeom : ∀ P : Instance n, (∀ i,∀ᵐ x ∂P.law i,x≤1) → floorMean ≤ P.expectedMaximum →
      ∃ z₀ ∈ Icc leftEnd (1/4:ℝ),
        (∀ z ∈ Icc leftEnd (1/4:ℝ),(z-z₀)^2 ≤
          D*(if P.totalFirstMoment≤S₀ then 1 else 1+P.positiveCount)*
            normalizedScalarGap P (normalizedCoefficient z)) ∧
        (S₀<P.totalFirstMoment → ∀ z ∈ Icc leftEnd (1/4:ℝ),
          η/(1+P.positiveCount)<normalizedScalarGap P (normalizedCoefficient z)))
    (hlocal : ∀ P : Instance n, (∀ i,∀ᵐ x ∂P.law i,x≤1) →
      P.totalFirstMoment ≤ S₀ → floorMean ≤ P.expectedMaximum →
      ∀ z ∈ Icc leftEnd (1/2:ℝ), ∀ v ∈ Icc leftEnd (1/2:ℝ),
        (v-z)^2 ≤ K*(scalarGap P 1 z+scalarGap P 1 v))
    (htarget : ∀ P : Instance n, (∀ i,∀ᵐ x ∂P.law i,x≤1) →
      floorMean ≤ P.expectedMaximum → P.expectedMaximum ≤ 1/64 →
      P.positiveCount ≤ 2*Real.log (m:ℝ) →
      (S₀<P.totalFirstMoment → ∀ z ∈ Icc leftEnd (1/4:ℝ),
        η/(1+P.positiveCount)<normalizedScalarGap P (normalizedCoefficient z)) →
      leftEnd/400*(P.intervalScalarRatio leftEnd (1/4)-optimalCompetitiveRatio)-L/m ≤
        (∫ x,empiricalTarget leftEnd (1/4) x ∂P.trainingCoordinateLaw m)-optimalCompetitiveRatio)
    (hresp : ∀ P : Instance n, (∀ i,∀ᵐ x ∂P.law i,x≤1) → P.expectedMaximum ≤ 1/64 →
      ∀ (Seed : Type) [MeasurableSpace Seed] (ν : Measure Seed) [IsProbabilityMeasure ν],
        Response leftEnd S₀ floorMean κ s M c d P ν m) :
    BoundedMargin (Runtime.learner n m (m*n) leftEnd d s (8*M*root n) p shift hJ) (a/n) := by
  intro P hmean hcount hc
  have hlo := left_range.1
  have hl := left_range.2.le
  have hμ : 0 < floorMean := boundedMeanFloor_positive
  have hwidth : 8 ≤ 8*M*root n := by
    have hroot : 1 ≤ root n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact (show 8 ≤ 8*M by linarith).trans (le_mul_of_one_le_right (by linarith) hroot)
  have hsize : (m:ℝ)*n*(1/4-leftEnd) ≤ (↑(m*n) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hleft := (discreteLowerCoefficient_endpoint_gap floorMean floorMean hμ le_rfl
    boundedMeanFloor_lt_upper.le P hc hmean.1).2
  obtain ⟨z₀,hz₀,hg,hfloor⟩ := hgeom P hc hmean.1
  let ν := Runtime.targetLaw n m (m*n) hJ
  let ξ := Runtime.policyLaw n m (m*n) leftEnd hJ
  let f := Runtime.targetEstimate n m (m*n) hJ
  let u := Runtime.policyEstimate n m (m*n) leftEnd hJ
  have hf := Runtime.targetEstimate_measurable (n:=n) (m:=m) hJ
  have hu := Runtime.policyEstimate_measurable (n:=n) (m:=m) leftEnd hJ
  have hfC : TargetConfidence P ν leftEnd (m*n) f := by
    intro j
    filter_upwards [reservoir_unit (m:=m) P hc] with q hq
    have h := Validation.grid_range hl j
    exact Runtime.target_confidence hm hJ q hq _ ⟨hlo.le.trans h.1,h.2.trans (by norm_num)⟩
  have huC : ∀ q : Reservoir n m, (∀ i l,q i l ∈ Icc (0:ℝ) 1) →
      Validation.confidence ξ leftEnd u (m*n) q :=
    fun q hq => Runtime.policy_confidence hlo hl hJ q hq
  have hx := executed_margin P hc hmean.2 hm hcount ν ξ hlo hl hd.le hd' hp hs s
    (8*M*root n) f hf u hu hJ hsize hfC huC hμ hmean.1 hκ hD hK hd hwidth rfl
    hcost hscale (hresp P hc hmean.2 _ _) hleft hz₀ hg hfloor
    (fun hsmall z hz v hv => hlocal P hc hsmall hmean.1 z
      ⟨hz.1,hz.2.trans (by norm_num)⟩ v ⟨hv.1,hv.2.trans (by norm_num)⟩)
    (htarget P hc hmean.1 hmean.2 hcount hfloor)
  refine ⟨?_,hx⟩
  filter_upwards with ω
  exact Validation.numerical_accepts_cap (bank ν (m*n)) ξ leftEnd d s (8*M*root n) p u
    (shiftedTarget leftEnd shift f) (Runtime.family_measurable _ _ _ _ _ u hu)
    (shifted_measurable _ _ f hf) ω.2.2 ω.1 ω.2.1

end
end ProphetSecretary.FixedHorizon
