import ProphetSecretary.Statistics.DiscreteCalibratedLearner
import ProphetSecretary.Probability.FiniteQueryConfidence

/-!
# Confidence of the implemented target queries

The empirical-or-zero rows are fixed before the independent grid seed
array is drawn. Integrating each fixed-input confidence guarantee and
applying a finite union bound controls target failure by `1/m²`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} [NeZero m] {TSeed : Type} [MeasurableSpace TSeed]

noncomputable def discreteTargetQueryFailure (lo hi : ℝ) (estimate : DiscreteTargetEstimator n m TSeed)
    (p : Reservoir n m × (Fin (J+1) → TSeed)) : Prop :=
  ∃ j : Fin (J+1),1/(m:ℝ)<
    |estimate (calibratedReservoir p.1) (familyCoefficient lo hi J j.val) (p.2 j)-
      optimalScalarValue (totalEmpiricalInstance (calibratedReservoir p.1)) 1 (familyCoefficient lo hi J j.val)|

lemma measurableSet_discreteTargetSingleFailure (lo hi : ℝ)
    (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    (j : Fin (J+1)) (hz : 0≤familyCoefficient lo hi J j.val) :
    MeasurableSet {p : Reservoir n m × TSeed | 1/(m:ℝ)<
      |estimate (calibratedReservoir p.1) (familyCoefficient lo hi J j.val) p.2-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir p.1)) 1 (familyCoefficient lo hi J j.val)|} := by
  have hQ : Measurable (fun p : Reservoir n m × TSeed => calibratedReservoir p.1) :=
    measurable_calibratedReservoir.comp measurable_fst
  have hValue : Measurable (fun p : Reservoir n m × TSeed => optimalScalarValue
      (totalEmpiricalInstance (calibratedReservoir p.1)) 1 (familyCoefficient lo hi J j.val)) :=
    measurable_optimalScalarValue_totalEmpirical
    (fun i l => (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hQ))
    measurable_const measurable_const (fun _ => zero_lt_one) (fun _ => hz)
  have hEstimate : Measurable (fun p : Reservoir n m × TSeed =>
      estimate (calibratedReservoir p.1) (familyCoefficient lo hi J j.val) p.2) :=
    he.comp (hQ.prodMk (measurable_const.prodMk measurable_snd))
  exact measurableSet_lt measurable_const (hEstimate.sub hValue).abs

lemma measurableSet_discreteTargetQueryFailure (lo hi : ℝ)
    (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    (hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val) :
    MeasurableSet {p : Reservoir n m × (Fin (J+1) → TSeed) | discreteTargetQueryFailure lo hi estimate p} := by
  unfold discreteTargetQueryFailure
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro j
  have hEval : Measurable (fun p : Reservoir n m × (Fin (J+1) → TSeed) => (p.1,p.2 j)) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have hSet := (measurableSet_discreteTargetSingleFailure lo hi estimate he j (hz j)).preimage hEval
  simpa only [Set.preimage_setOf_eq] using hSet

/-- The confidence statement is on the actual first-block / target
seed-array law. No coefficient has been selected using these seeds. -/
theorem discreteTargetQueryFailure_probability (μ : Measure (Reservoir n m)) [IsProbabilityMeasure μ]
    (ν : Measure TSeed) [IsProbabilityMeasure ν] (lo hi : ℝ)
    (estimate : DiscreteTargetEstimator n m TSeed)
    (he : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => estimate p.1 p.2.1 p.2.2))
    (hz : ∀ j : Fin (J+1),0≤familyCoefficient lo hi J j.val)
    (hConf : ∀ j : Fin (J+1),∀ᵐ q ∂μ,
      ν.real {s | 1/(m:ℝ)< |estimate (calibratedReservoir q) (familyCoefficient lo hi J j.val) s-
        optimalScalarValue (totalEmpiricalInstance (calibratedReservoir q)) 1 (familyCoefficient lo hi J j.val)|}≤
          1/((m:ℝ)^2*(J+1))) :
    (μ.prod (Measure.pi (fun _ : Fin (J+1) => ν))).real
      {p | discreteTargetQueryFailure lo hi estimate p}≤1/(m:ℝ)^2 := by
  let E : Fin (J+1) → Set (Reservoir n m × TSeed) := fun j =>
    {p | 1/(m:ℝ)< |estimate (calibratedReservoir p.1) (familyCoefficient lo hi J j.val) p.2-
      optimalScalarValue (totalEmpiricalInstance (calibratedReservoir p.1)) 1 (familyCoefficient lo hi J j.val)|}
  have h := finite_fresh_query_failure_probability_le μ ν E
    (fun j => measurableSet_discreteTargetSingleFailure lo hi estimate he j (hz j))
    (fun _ => 1/((m:ℝ)^2*(J+1))) hConf
  change (μ.prod (Measure.pi (fun _ : Fin (J+1) => ν))).real {p | discreteTargetQueryFailure lo hi estimate p}≤_ at h
  have hSum : (∑ _j : Fin (J+1),1/((m:ℝ)^2*(J+1)))=1/(m:ℝ)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have hm : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hJ : (J:ℝ)+1≠0 := by positivity
    field_simp
  exact h.trans_eq hSum

end ProphetSecretary.Statistics.Calibration
