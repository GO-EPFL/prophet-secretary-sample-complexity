import ProphetSecretary.Statistics.DiscreteFamilyDuration
import ProphetSecretary.Statistics.DiscreteReportedDuration

/-!
# Duration calibration for the actual discrete family

The first block and target are fixed. Independent validation profiles,
comparison coins and auxiliary tags give the reported-mean inequalities
used before averaging over the first block and target queries.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} [NeZero n] [NeZero m] {PSeed : Type} [MeasurableSpace PSeed]

/-- The implemented lower policy reports a mean within the explicit mesh
error and the quadratic terminal error of the auxiliary rank. -/
theorem discreteFamily_reportedDuration_bounds (P : Instance n) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    (hPInt : Integrable Instance.maximum P.valuesLaw) (hM : P.expectedMaximum≤1/64)
    {lo : ℝ} (hlo : 0<lo) (hord : lo≤1/4) (hJ : 0<J)
    (hSize : (m:ℝ)*(1/4-lo)≤(J:ℝ))
    (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (hq : ∀ i l,0≤q i l) (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m lo < |estimate (calibratedReservoir q) A u z s-
        (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤
        discretePolicyFailureBound n m J)
    {ρ : ℝ} (hρ : ρ∈Icc (1/2:ℝ) (3/4))
    (z : Fin m → (World n (PolicyQueryArray n J PSeed)×ℝ)×ℝ)
    (hz : ∀ l,(z l).2∈Icc (0:ℝ) 1) :
    let μ := P.worldLaw (policyQueryArrayLaw (n:=n) (J:=J) ν)
    let t := discreteValidationTimes (J:=J) lo (1/4) estimate q
    let hρ' : ρ∈Ioc (0:ℝ) 1 := ⟨by linarith only [hρ.1],hρ.2.trans (by norm_num)⟩
    let c := discreteSelectedCategory (fun l => orderedDurationIndex (t (z l).1.1) (z l).1.2) ρ
    let g := discreteValidationError μ t (NeZero.pos m) ρ hρ' z
    let T := (frozenDiscreteFamilyPolicy lo (1/4) estimate q (validationPolicyIndex c)).meanDuration P (policyQueryArrayLaw ν)
    T≤ρ+g+(if c=0 then 1 else 0) ∧ ρ+g-(1/lo+6)/(m:ℝ)-2*g^2≤T := by
  let μ := P.worldLaw (policyQueryArrayLaw (n:=n) (J:=J) ν)
  let t := discreteValidationTimes (J:=J) lo (1/4) estimate q
  have ht : ∀ j,Measurable (fun y => t y j) :=
    fun j => measurable_discreteValidationTimes lo (1/4) estimate he measurable_const measurable_id j
  have hMono : ∀ y,Monotone (t y) := discreteValidationTimes_monotone hord estimate q
  have hRange : ∀ y j,t y j∈Icc (0:ℝ) 1 := discreteValidationTimes_range lo (1/4) estimate q
  have hAdj : ∀ j : Fin J,(∫ y,t y j.succ ∂μ)-(∫ y,t y j.castSucc ∂μ)≤(1/lo+6)/(m:ℝ) := by
    intro j
    rw [discreteValidationTimes_mean_eq P ν lo (1/4) estimate q j.succ,
      discreteValidationTimes_mean_eq P ν lo (1/4) estimate q j.castSucc]
    exact discreteFamily_adjacent_meanDuration P ν hlo hord hJ hSize estimate he q hq hP hConf j
  have hLast : 15/16≤∫ y,t y (Fin.last J) ∂μ :=
    discreteFamily_last_reportedMean_ge P ν hPInt hM hlo.le hord hJ estimate he q
  have h := discreteReportedDuration_auxiliary_bounds μ t ht hMono hRange (NeZero.pos m)
    (by positivity : 0≤(1/lo+6)/(m:ℝ)) hρ hAdj hLast z hz
  dsimp only at h ⊢
  rw [discreteValidationTimes_mean_eq P ν lo (1/4) estimate q] at h
  exact h

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} [NeZero m] {PSeed : Type} [MeasurableSpace PSeed]

/-- The upper duration calibration bound holds for every first block. -/
theorem discreteFamily_reportedDuration_upper (P : Instance n) (ν : Measure PSeed) [IsProbabilityMeasure ν]
    {lo hi : ℝ} (hord : lo≤hi) (estimate : ContinuationEstimator n m PSeed)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) (q : Reservoir n m)
    (ρ : ℝ) (hρ : ρ∈Ioc (0:ℝ) 1)
    (z : Fin m → (World n (PolicyQueryArray n J PSeed)×ℝ)×ℝ)
    (hz : ∀ l,(z l).2∈Icc (0:ℝ) 1) :
    let μ := P.worldLaw (policyQueryArrayLaw (n:=n) (J:=J) ν)
    let t := discreteValidationTimes (J:=J) lo hi estimate q
    let c := discreteSelectedCategory (fun l => orderedDurationIndex (t (z l).1.1) (z l).1.2) ρ
    let g := discreteValidationError μ t (NeZero.pos m) ρ hρ z
    (frozenDiscreteFamilyPolicy lo hi estimate q (validationPolicyIndex c)).meanDuration P (policyQueryArrayLaw ν)≤
      ρ+g+(if c=0 then 1 else 0) := by
  let μ := P.worldLaw (policyQueryArrayLaw (n:=n) (J:=J) ν)
  let t := discreteValidationTimes (J:=J) lo hi estimate q
  have ht : ∀ j,Measurable (fun y => t y j) :=
    fun j => measurable_discreteValidationTimes lo hi estimate he measurable_const measurable_id j
  have h := discreteReportedDuration_auxiliary_upper μ t ht
    (discreteValidationTimes_monotone hord estimate q) (discreteValidationTimes_range lo hi estimate q)
    (NeZero.pos m) ρ hρ z hz
  dsimp only at h ⊢
  rw [discreteValidationTimes_mean_eq P ν lo hi estimate q] at h
  exact h

end ProphetSecretary.Statistics.Calibration
