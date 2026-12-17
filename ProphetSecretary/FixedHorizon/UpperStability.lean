import ProphetSecretary.FixedHorizon.UpperTransfer
import ProphetSecretary.Model.EmpiricalLearner
import ProphetSecretary.Model.EmpiricalConditionalValues
import ProphetSecretary.Statistics.EmpiricalSelectedRate

/-!
# Empirical full-trajectory duration error

The coefficients may depend on all the empirical samples. The error estimate
uses the selected-coefficient regret theorem at the two displaced coefficients
and the manuscript's duration stability for the ordinary, unclipped rules.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n k : ℕ}

def timeError (P Q : Instance n) (z : ℝ) : ℝ :=
  ∫ ω, |stop (fullRule Q z) ω - stop (fullRule P z) ω| ∂P.worldLaw (Measure.dirac ())

def designRegret (P Q : Instance n) (z : ℝ) : ℝ :=
  optimalScalarValue P 1 z -
    ∫ ω : World n Unit, 1*(fullRule Q z).reward ω.2.2 Finset.univ ω.1 ω.2.1 +
      z * stop (fullRule Q z) ω ∂P.worldLaw (Measure.dirac ())

lemma timeError_bound (P Q : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {z : ℝ} (hz : 0 < z) :
    timeError P Q z ≤ Real.sqrt (8 * designRegret P Q z / z) := by
  let π := Q.valuePolicy hQ zero_le_one hz.le
  let ρ := P.valuePolicy hP zero_le_one hz.le
  have hop := P.valuePolicy_optimal hP zero_lt_one hz.le
  have hstab := π.duration_stability ρ P hP zero_lt_one hz hop
  have h1 : Measurable (stop (fullRule Q z)) :=
    (fullRule Q z).measurable_worldTime π.measurable_rule Finset.univ
  have h2 : Measurable (stop (fullRule P z)) :=
    (fullRule P z).measurable_worldTime ρ.measurable_rule Finset.univ
  have hmeas : Measurable (fun ω => |stop (fullRule Q z) ω - stop (fullRule P z) ω|) :=
    continuous_abs.measurable.comp (h1.sub h2)
  have hmap := π.pairWorldLeft_measurePreserving ρ P
  have hchange := hmap.hasLaw.integral_comp hmeas.aestronglyMeasurable
  exact hchange.symm.le.trans hstab

theorem response_transfer (P Q : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hM : P.expectedMaximum ≤ 1/64)
    {z d s : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hz : d < z) (hzHi : z+d ≤ 1/2) :
    (∫ ω, lateDifference P z d (2*s) ω ∂P.worldLaw (Measure.dirac ())) -
      timeError P Q (z+d) - (1+1/s) * timeError P Q (z-d) ≤
      branchResponse P Q z d s := by
  let ν := Measure.dirac ()
  let μ := P.worldLaw ν
  have hclock : ∀ᵐ ω : World n Unit ∂μ, ∀ i, ω.2.1 i ∈ Ico (0:ℝ) 1 := by
    have hne : ∀ᵐ ω : World n Unit ∂μ, ∀ i, ω.2.1 i ≠ 1 :=
      ae_all_iff.mpr fun i => (P.world_clock_measurePreserving ν i).quasiMeasurePreserving.ae
        (Instance.uniformClock.ae_ne 1)
    filter_upwards [P.world_clocks_mem_unitInterval ν,hne] with ω hu hn
    exact fun i => ⟨(hu i).1,lt_of_le_of_ne (hu i).2 (hn i)⟩
  have hI (c : ℝ) (hc : 0 ≤ c) :
      Integrable (fun ω => |stop (fullRule Q c) ω - stop (fullRule P c) ω|) μ :=
    ((P.integrable_worldTime ν (fullRule Q c)
      (Q.valueThreshold_policy_isMeasurable hQ zero_le_one hc) Finset.univ).sub
      (P.integrable_worldTime ν (fullRule P c)
        (P.valueThreshold_policy_isMeasurable hP zero_le_one hc) Finset.univ)).abs
  have hz0 := hd.trans hz.le
  have hp := add_nonneg hz0 hd
  have hm := sub_nonneg.mpr hz.le
  have hLate := lateDifference_integrable P hP hd hz.le (2*s)
  have hA := hI (z+d) hp
  have hB := (hI (z-d) hm).const_mul (1+1/s)
  have hBR : Integrable (fun ω => stop (forced Q z (z+d) s) ω -
      stop (forced Q z (z-d) s) ω) μ :=
    (P.integrable_worldTime ν _ (forced_measurable Q hQ hz0 hp s) Finset.univ).sub
      (P.integrable_worldTime ν _ (forced_measurable Q hQ hz0 hm s) Finset.univ)
  have hle := integral_mono_ae ((hLate.sub hA).sub hB) hBR
    (hclock.mono (fun ω hω => transfer_pathwise P Q hP hQ hM hs hd hz hzHi ω hω))
  rw [integral_sub' (hLate.sub hA) hB,integral_sub' hLate hA,integral_const_mul] at hle
  exact hle

end

end ProphetSecretary.FixedHorizon
