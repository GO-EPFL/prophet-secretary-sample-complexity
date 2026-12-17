import ProphetSecretary.FixedHorizon.UpperCalibration
import ProphetSecretary.Model.IntervalScalarRatio
import ProphetSecretary.Model.DurationCoefficientValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The interval minimizer and its empirical support

The optimal duration appears with the correct sign even when the ratio
minimum lies at an endpoint of the coefficient interval.
-/
open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model
variable {n : ℕ}

lemma minimizer_support (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi z : ℝ}
    (hlo : 0 < lo) (hz : z ∈ Icc lo hi)
    (hmin : P.intervalScalarRatio lo hi = P.durationScalarRatio z)
    {x : ℝ} (hx : x ∈ Icc lo hi) :
    0 ≤ (x-z) * ((P.valuePolicy (w := 1) (c := z) hP zero_le_one (hlo.le.trans hz.1)).expectedDuration P -
      P.intervalScalarRatio lo hi) := by
  let Γ := P.intervalScalarRatio lo hi
  let f := fun c => optimalScalarValue P 1 c - Γ * (P.expectedMaximum + c)
  have hz0 := hlo.trans_le hz.1
  have he : f z = 0 := by
    have heq : Γ * (P.expectedMaximum+z) = optimalScalarValue P 1 z :=
      (eq_div_iff (add_pos_of_nonneg_of_pos P.expectedMaximum_nonnegative hz0).ne').mp hmin
    exact sub_eq_zero.mpr heq.symm
  have hlocal : IsMinOn f (Icc lo hi) z := by
    intro t ht
    rw [he]
    exact sub_nonneg.mpr ((le_div_iff₀
      (add_pos_of_nonneg_of_pos P.expectedMaximum_nonnegative (hlo.trans_le ht.1))).mp
      (P.intervalScalarRatio_le_at hP hlo ht))
  have hder := (P.durationCoefficient_hasDerivAt hP zero_lt_one hz0).sub
    (((hasDerivAt_id' z).const_add P.expectedMaximum).const_mul Γ)
  have ht := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc lo hi).segment_subset hz hx)
  have hs := hlocal.localize.hasFDerivWithinAt_nonneg hder.hasFDerivAt.hasFDerivWithinAt ht
  simpa [Γ, ContinuousLinearMap.smulRight_apply] using hs

/-- Paper equation eq:target-support for a true and an arbitrary design
instance. Only the true ratio minimizer needs to be optimal. -/
theorem target_support_instance (P Q : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {lo hi z x : ℝ}
    (hlo : 0 < lo) (hz : z ∈ Icc lo hi) (hx : x ∈ Icc lo hi)
    (hmin : P.intervalScalarRatio lo hi = P.durationScalarRatio z) :
    let π := P.valuePolicy (w := 1) (c := z) hP zero_le_one (hlo.le.trans hz.1)
    let Γ := P.intervalScalarRatio lo hi
    let B := (π.scalarObjective Q 1 z - Γ*Q.expectedMaximum) -
      (π.scalarObjective P 1 z - Γ*P.expectedMaximum)
    let D := π.expectedDuration Q - π.expectedDuration P
    lo*(Γ-optimalCompetitiveRatio) + B + (x-z)*D ≤ scalarGap Q 1 x := by
  let π := P.valuePolicy (w := 1) (c := z) hP zero_le_one (hlo.le.trans hz.1)
  have hopt : π.scalarObjective P 1 z = optimalScalarValue P 1 z :=
    P.valuePolicy_optimal hP zero_lt_one (hlo.le.trans hz.1)
  have he := (eq_div_iff (add_pos_of_nonneg_of_pos P.expectedMaximum_nonnegative
    (hlo.trans_le hz.1)).ne').mp hmin
  change P.intervalScalarRatio lo hi * (P.expectedMaximum + z) = optimalScalarValue P 1 z at he
  have hval := scalarObjective_le_optimal π Q hQ zero_le_one (hlo.le.trans hx.1)
  rw [π.scalarObjective_eq Q hQ, one_mul] at hval
  have hop := hopt.trans he.symm
  rw [π.scalarObjective_eq P hP, one_mul] at hop
  dsimp only
  unfold scalarGap
  rw [one_mul, RandomizedPolicy.scalarObjective_eq _ Q hQ,
    RandomizedPolicy.scalarObjective_eq _ P hP, one_mul, one_mul]
  exact empirical_target_support hx.1 Q.expectedMaximum_nonnegative
    (P.intervalScalarRatio_bounds hP hlo (hz.1.trans hz.2)).1
    (minimizer_support P hP hlo hz hmin hx) hop hval (by ring) rfl

end ProphetSecretary.FixedHorizon
