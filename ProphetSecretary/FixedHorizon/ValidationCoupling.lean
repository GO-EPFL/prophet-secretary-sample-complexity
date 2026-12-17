import ProphetSecretary.FixedHorizon.ValidationOutcome
import ProphetSecretary.FixedHorizon.HybridAverage
import ProphetSecretary.Model.PolicySeedScalarTransport
import ProphetSecretary.Reach.CappedThresholdComparison

/-! # Comparing a validated numerical rule with its exact counterpart -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]


theorem compare (P : Instance n) (hcap : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1)
    (ν : Measure S) [IsProbabilityMeasure ν] (F : Family n m J S)
    (hF : ∀ j,(F j).IsMeasurable) (q : Reservoir n m) (j : Fin (J+1))
    (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z d p : ℝ} (hz : z ≤ 1/4) (hd : 0 ≤ d) (hdz : d ≤ z) (hp : p ∈ Icc (0:ℝ) 1)
    (s width : ℝ) (coins : S → (Unit × ℝ) × ℝ) (hc : MeasurePreserving coins ν mixedLaw)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : (P.worldLaw ν).real {ω | ∃ i,
      (F j).action (q,ω.2.2) Finset.univ ω.1 ω.2.1 i ≠
      (mixedRule Q z d s width p).action (coins ω.2.2) Finset.univ ω.1 ω.2.1 i} ≤ δ) :
    let H := countRule Q z d s width
    let E := mixedRule Q z d s width p
    let r := optimalScalarValue P 1 z - reward P ν F q j - z*duration P ν F q j
    |duration P ν F q j - E.meanDuration P mixedLaw| ≤ δ ∧
    r ≤ policyRegret P mixedLaw E z + 2*δ ∧
    ∀ i, duration P ν F q j + p*(H.reachProbability P coinLaw i - H.meanDuration P coinLaw) -
      2*δ ≤ reach P ν F q j i := by
  let E := mixedRule Q z d s width p
  let π := (F j).pullbackSeed (Prod.mk q)
  let σ := E.pullbackSeed coins
  have hπ : π.IsMeasurable := (F j).pullbackSeed_measurable (hF j)
    (measurable_const.prodMk measurable_id)
  have hE := mixedRule_measurable Q hQ hd hdz s width p
  have hσ : σ.IsMeasurable := E.pullbackSeed_measurable hE hc.measurable
  have hP := P.integrable_maximum_of_bounded hcap
  have hz0 := hd.trans hdz
  let R := RandomizedPolicy.ofRule mixedLaw E hE
  let A := policyAt ν F hF q j
  let B := R.pullbackSeed ν coins hc.measurable
  change (P.worldLaw ν).real {ω | π.actionDisagreement σ ω.2.2 ω.1 ω.2.1} ≤ δ at hbad
  have h1 := (π.meanDuration_sub_le_disagreement σ hπ hσ P ν).trans hbad
  have h2 := σ.meanDuration_sub_le_disagreement π hσ hπ P ν
  have hSymm : {ω : World n S | σ.actionDisagreement π ω.2.2 ω.1 ω.2.1} =
      {ω | π.actionDisagreement σ ω.2.2 ω.1 ω.2.1} := by
    ext ω
    simp only [Policy.actionDisagreement,ne_comm]
  rw [hSymm] at h2
  have hT : σ.meanDuration P ν = E.meanDuration P mixedLaw :=
    R.pullbackSeed_expectedDuration ν coins hc.measurable hc P
  have hN : duration P ν F q j = π.meanDuration P ν := duration_eq P ν F q j
  rw [hT,← hN] at h1 h2
  refine ⟨abs_le.mpr ⟨by linarith only [h2,hbad],h1⟩,?_,?_⟩
  · have hs := RandomizedPolicy.ofRule_scalarObjective_sub_le_disagreement P hcap ν π σ hπ hσ hz0
    have hu := hs.trans (mul_le_mul_of_nonneg_left hbad (by linarith : 0 ≤ 1+z))
    change B.scalarObjective P 1 z - A.scalarObjective P 1 z ≤ (1+z)*δ at hu
    have he : B.scalarObjective P 1 z = R.scalarObjective P 1 z :=
      R.pullbackSeed_scalarObjective ν coins hc.measurable hc P hP 1 z
    rw [he,A.scalarObjective_eq P hP,one_mul] at hu
    change optimalScalarValue P 1 z - A.expectedReward P - z*duration P ν F q j ≤
      optimalScalarValue P 1 z - R.scalarObjective P 1 z + 2*δ
    rw [duration_policy_eq P ν F hF]
    linarith only [hu,mul_le_mul_of_nonneg_right hz hδ,hδ]
  · intro i
    have hq := (π.reachProbability_reverse_le_disagreement σ P ν i).trans
      (add_le_add le_rfl hbad)
    have hqE : σ.reachProbability P ν i = E.reachProbability P mixedLaw i :=
      R.pullbackSeed_reachProbability ν coins hc.measurable hc P i
    have hqN : reach P ν F q j i = π.reachProbability P ν i := reach_eq P ν F hF q j i
    rw [hqE,← hqN] at hq
    have hm := mixed_reach P Q hQ hd hdz hp s width i
    dsimp only at hm
    unfold E at h1 hq
    linarith only [h1,hq,hm]

end

end ProphetSecretary.FixedHorizon.Validation
