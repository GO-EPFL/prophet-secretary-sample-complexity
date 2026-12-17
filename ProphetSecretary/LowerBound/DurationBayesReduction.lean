import ProphetSecretary.LowerBound.DurationGuaranteeTransfer
import ProphetSecretary.Analysis.DurationLowerScales
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From a two-sign excess bound to an inverse-linear budget bound

The experiment, signal and error constants are fixed before accuracy,
budget and learner. The tilt is proportional to accuracy; the base
instance is chosen next from the critical sequence, and zero padding
last. The same zero-simulated learner is evaluated under both signs.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace ProphetSecretary.LowerBound.Experiment
open ProphetSecretary.Model ProphetSecretary.Analysis

/-- The final quantitative reduction for a duration-shift experiment.
The actual product-tilt upper bound is supplied by `DurationBayesUpper`.
No statistical property is built into the experiment data structure. -/
theorem duration_bayes_reduction (E : Experiment) (πopt : ∀ j,RandomizedPolicy (E.size j))
    {α H v b A B C : ℝ} (hα : 0<α) (hH : 0≤H) (hv : 0<v) (hvα : v<α) (hb : 0<b)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hWeight : ∀ j,E.weight j∈Icc α (1-α))
    (hCap : ∀ j θ,|θ|≤1/4 → ∀ i,∀ᵐ x ∂(E.law j θ).law i,x≤H)
    (hCritical : Tendsto (fun j => E.baseWeightGap j (πopt j) 0) atTop (𝓝 (0:ℝ)))
    (hUpper : ∀ (j k : ℕ) (L : Learner (E.size j) k) (t : ℝ),0<t → t≤1/4 →
      (E.trainedDurationShiftedExcess j L t v+E.trainedDurationShiftedExcess j L (-t) (-v))/2≤
        E.baseWeightGap j (πopt j) 0-v*b*t+A*(k:ℝ)*t^2+B*t^(4/3:ℝ)+C*t^2) :
    ∃ a ε0 : ℝ,0<a ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      ∀ k : ℕ,FeasibleBudget ε k → a/ε≤(k:ℝ) := by
  let d := v*b
  have hd : 0<d := mul_pos hv hb
  let a0 := durationLowerSampleMass d A
  let radius := durationLowerTiltRadius d B C
  let scale := 8*(H+2)/d
  let a := a0/scale
  let ε0 := min 1 (radius/scale)
  have ha0 : 0<a0 := durationLowerSampleMass_pos hd hA
  have hradius : 0<radius := durationLowerTiltRadius_pos hd hB hC
  have hScale : 0<scale := by dsimp only [scale]; positivity
  have hε0 : 0<ε0 := lt_min zero_lt_one (div_pos hradius hScale)
  refine ⟨a,ε0,div_pos ha0 hScale,hε0,?_⟩
  intro ε hε k hFeasible
  by_contra hk
  have hεpos : 0<ε := hε.1
  have hkSmall : (k:ℝ)*ε<a := (lt_div_iff₀ hεpos).mp (not_le.mp hk)
  let t := scale*ε
  have ht : 0<t := mul_pos hScale hεpos
  have htRadius : t<radius := by
    have h := hε.2.trans_le (min_le_right 1 (radius/scale))
    have h' := (lt_div_iff₀ hScale).mp h
    simpa only [t,mul_comm] using h'
  have htQuarter : t≤1/4 := htRadius.le.trans (min_le_left _ _)
  have hkMass : (k:ℝ)*t≤a0 := by
    have h := mul_lt_mul_of_pos_left hkSmall hScale
    have he : scale*a=a0 := by dsimp only [a]; field_simp
    rw [he] at h
    dsimp only [t]
    nlinarith only [h]
  have hErrors := durationLower_errors_le hd hA hB hC ht htRadius.le k hkMass
  let η := min (t^2) (d*t/8)
  have hη : 0<η := lt_min (sq_pos_of_pos ht) (by positivity)
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hCritical η hη).exists
  rw [Real.dist_eq,sub_zero] at hj
  have hCriticalSmall : E.baseWeightGap j (πopt j) 0≤d*t/8 :=
    (le_abs_self _).trans (hj.le.trans (min_le_right _ _))
  obtain ⟨N,hN,hNError⟩ := exists_duration_zeroPadding_error (show 0<d*t/8 by positivity)
  obtain ⟨learners,hGuarantee⟩ := hFeasible
  let L := learners (E.size j+N)
  let base := L.removeZeros
  have hUp := hUpper j k base t ht htQuarter
  have hUpFinal : (E.trainedDurationShiftedExcess j base t v+E.trainedDurationShiftedExcess j base (-t) (-v))/2≤-d*t/2 := by
    change _≤E.baseWeightGap j (πopt j) 0-d*t+A*(k:ℝ)*t^2+B*t^(4/3:ℝ)+C*t^2 at hUp
    linarith only [hUp,hErrors,hCriticalSmall]
  have hPlus := hCap j t (by rwa [abs_of_pos ht])
  have hMinus := hCap j (-t) (by simpa only [abs_neg,abs_of_pos ht] using htQuarter)
  have hwU : E.weight j∈Icc (0:ℝ) 1 :=
    ⟨hα.le.trans (hWeight j).1,by linarith only [(hWeight j).2,hα]⟩
  have hCPlus : 1-E.weight j-v∈Icc (0:ℝ) 2 := by
    constructor <;> linarith only [(hWeight j).1,(hWeight j).2,hv,hvα,hα]
  have hCMinus : 1-E.weight j-(-v)∈Icc (0:ℝ) 2 := by
    constructor <;> linarith only [(hWeight j).1,(hWeight j).2,hv,hvα,hα]
  have hLoPlus := E.removedZeros_durationShiftedExcess_ge j L (hGuarantee (E.size j+N))
    hεpos.le hH t v hPlus hN hwU hCPlus
  have hLoMinus := E.removedZeros_durationShiftedExcess_ge j L (hGuarantee (E.size j+N))
    hεpos.le hH (-t) (-v) hMinus hN hwU hCMinus
  have hAccuracy : ε*(H+2)=d*t/8 := by dsimp only [t,scale]; field_simp
  change -ε*(H+2)-40/Real.sqrt (N:ℝ)≤E.trainedDurationShiftedExcess j base t v at hLoPlus
  change -ε*(H+2)-40/Real.sqrt (N:ℝ)≤E.trainedDurationShiftedExcess j base (-t) (-v) at hLoMinus
  have hSignal : 0<d*t := mul_pos hd ht
  nlinarith only [hUpFinal,hLoPlus,hLoMinus,hNError,hAccuracy,hSignal]

end ProphetSecretary.LowerBound.Experiment
