import ProphetSecretary.FixedHorizon.UpperSelected
import ProphetSecretary.Model.TrainingZeroSimulation
import ProphetSecretary.Model.UniformPolicyMixture

/-! # A fresh mixing coin for the calibrated count rule -/

open MeasureTheory Set Filter
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable section

variable {n : ℕ}

def mixedRule (Q : Instance n) (z d s width p : ℝ) : Policy ((Unit × ℝ) × ℝ) n :=
  ((clippedRule Q z).comapSeed Prod.fst).uniformMix (countRule Q z d s width) p

def mixedLaw : Measure ((Unit × ℝ) × ℝ) := coinLaw.prod Instance.uniformClock

instance mixedLaw_probability : IsProbabilityMeasure mixedLaw := by unfold mixedLaw; infer_instance

lemma mixedRule_measurable (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z d : ℝ} (hd : 0 ≤ d) (hz : d ≤ z) (s width p : ℝ) :
    (mixedRule Q z d s width p).IsMeasurable :=
  Policy.uniformMix_isMeasurable _ _
    (Policy.comapSeed_isMeasurable measurable_fst _ (forced_measurable Q hQ
      (hd.trans hz) (hd.trans hz) 0))
    (countRule_measurable Q hQ hd hz s width) p

theorem mixed_reach (P Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z d p : ℝ} (hd : 0 ≤ d) (hz : d ≤ z) (hp : p ∈ Icc (0:ℝ) 1)
    (s width : ℝ) (i : Fin n) :
    let H := countRule Q z d s width
    let R := mixedRule Q z d s width p
    R.meanDuration P mixedLaw + p*(H.reachProbability P coinLaw i-H.meanDuration P coinLaw) ≤
      R.reachProbability P mixedLaw i := by
  let C : Policy (Unit × ℝ) n := (clippedRule Q z).comapSeed Prod.fst
  let H := countRule Q z d s width
  have hC : C.IsMeasurable := Policy.comapSeed_isMeasurable measurable_fst _
    (forced_measurable Q hQ (hd.trans hz) (hd.trans hz) 0)
  have hH : H.IsMeasurable := countRule_measurable Q hQ hd hz s width
  have hle : C.meanDuration P coinLaw ≤ C.reachProbability P coinLaw i := by
    rw [C.reachProbability_eq_mean_pending hC]
    exact integral_mono (P.integrable_worldTime coinLaw C hC Finset.univ)
      (P.integrable_pendingTime coinLaw C hC i)
      (fun ω => forced_domination Q hQ (hd.trans hz) (hd.trans hz) 0 i
        (ω.1,ω.2.1,ω.2.2.1))
  change (C.uniformMix H p).meanDuration P (coinLaw.prod Instance.uniformClock) + _ ≤
    (C.uniformMix H p).reachProbability P (coinLaw.prod Instance.uniformClock) i
  rw [C.uniformMix_meanDuration H hC hH P coinLaw hp,C.uniformMix_reachProbability H hC hH P coinLaw hp i]
  linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hp.2)]

end

end ProphetSecretary.FixedHorizon
