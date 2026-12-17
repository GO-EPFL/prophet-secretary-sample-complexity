import ProphetSecretary.Model.CapAcceptanceImprovement
import ProphetSecretary.Statistics.EmpiricalSelectedRate

/-!
# The empirical scalar learner with unconditional cap acceptance

Every training outcome uses the empirical continuation, clipped by the
cap decision and the zero-rejection convention. There is no empirical
maximum guard. At positive coefficients its true-law scalar payoff is
at least that of the raw empirical canonical policy when `M+z≤1`.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Model
variable {n k : ℕ} [NeZero k] {Seed : Type} [MeasurableSpace Seed]

noncomputable def empiricalClippedSelectedPolicy (Z : Reservoir n k × Seed → ℝ) :
    Policy (Reservoir n k × Seed) n :=
  cappedHistoryThresholdPolicy (fun p t i H => empiricalValueThreshold p.1 1 (Z p) (unseen H) t i)

lemma empiricalClippedSelectedPolicy_isMeasurable {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z) :
    (empiricalClippedSelectedPolicy Z).IsMeasurable := by
  apply cappedHistoryThresholdPolicy_isMeasurable
  let Ω := (Reservoir n k × Seed) × (ℝ × (Fin n × (ℝ × History n)))
  have hy (i : Fin n) (j : Fin k) : Measurable (fun p : Ω => p.1.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have ht : Measurable (fun p : Ω => p.2.1) := by fun_prop
  have hi : Measurable (fun p : Ω => p.2.2.1) := by fun_prop
  have hA : Measurable (fun p : Ω => unseen p.2.2.2.2) := measurable_unseen.comp (by fun_prop)
  exact measurable_empiricalValueThreshold hy measurable_const (hZ.comp measurable_fst) ht hA hi

noncomputable def Learner.empiricalClipped (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : Reservoir n k × Seed → ℝ) (hZ : Measurable Z) : Learner n k :=
  Learner.ofSamplePolicy Seed ν (empiricalClippedSelectedPolicy Z) (empiricalClippedSelectedPolicy_isMeasurable hZ)

lemma Learner.empiricalClipped_frozenRule (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : Reservoir n k × Seed → ℝ) (hZ : Measurable Z) (y : Reservoir n k) (r : Seed)
    (hz : 0≤Z (y,r)) :
    (Learner.empiricalClipped ν Z hZ).frozenRule y r=canonicalCappedPolicy (totalEmpiricalInstance y) (Z (y,r)) := by
  have he : ((Learner.empiricalClipped ν Z hZ).frozenRule y r).decide=
      (canonicalCappedPolicy (totalEmpiricalInstance y) (Z (y,r)) : Policy Unit n).decide := by
    funext s t i x H
    cases s
    change (Learner.ofSamplePolicy Seed ν (empiricalClippedSelectedPolicy Z)
      (empiricalClippedSelectedPolicy_isMeasurable hZ)).policy.decide (y,r) t i x H=_
    rw [Learner.ofSamplePolicy_decide]
    change Decidable.decide (x=1 ∨ (0<x ∧ empiricalValueThreshold y 1 (Z (y,r)) (unseen H) t i≤x))=_
    rw [empiricalValueThreshold_eq y (by norm_num : (0:ℝ)<1) hz]
    rfl
  exact congrArg Policy.mk he

lemma Learner.empiricalClipped_frozen_scalarObjective (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : Reservoir n k × Seed → ℝ) (hZ : Measurable Z) (y : Reservoir n k) (r : Seed)
    (hz : 0≤Z (y,r)) (P : Instance n) :
    ((Learner.empiricalClipped ν Z hZ).frozenRandomizedPolicy y r).scalarObjective P 1 (Z (y,r))=
      ((totalEmpiricalInstance y).canonicalCappedRandomizedPolicy (totalEmpiricalInstance_integrable y) (Z (y,r)) hz).scalarObjective P 1 (Z (y,r)) := by
  have hRule := Learner.empiricalClipped_frozenRule ν Z hZ y r hz
  change (∫ ω : World n Unit,1*((Learner.empiricalClipped ν Z hZ).frozenRule y r).reward ω.2.2 Finset.univ ω.1 ω.2.1+
    Z (y,r)*((Learner.empiricalClipped ν Z hZ).frozenRule y r).stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()))=_
  simp_rw [hRule]
  rfl

lemma Learner.rawEmpirical_frozen_scalarObjective (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : Reservoir n k × Seed → ℝ) (hZ : Measurable Z) (y : Reservoir n k) (r : Seed)
    (hz : 0≤Z (y,r)) (P : Instance n) :
    ((Learner.empiricalWithSelectedWeights Seed ν (fun _ => 1) Z measurable_const hZ).frozenRandomizedPolicy y r).scalarObjective P 1 (Z (y,r))=
      ((totalEmpiricalInstance y).valuePolicy (totalEmpiricalInstance_integrable y) zero_le_one hz).scalarObjective P 1 (Z (y,r)) := by
  let L := Learner.empiricalWithSelectedWeights Seed ν (fun _ => 1) Z measurable_const hZ
  let π := (totalEmpiricalInstance y).valuePolicy (totalEmpiricalInstance_integrable y) zero_le_one hz
  have hdec : (L.frozenRule y r).decide=π.rule.decide := by
    funext s t i x H
    cases s
    exact Learner.empiricalWithSelectedWeights_decide Seed ν (fun _ => 1) Z measurable_const hZ y r (by norm_num) hz t i x H
  have hRule : L.frozenRule y r=π.rule := congrArg Policy.mk hdec
  change (∫ ω : World n Unit,1*(L.frozenRule y r).reward ω.2.2 Finset.univ ω.1 ω.2.1+
    Z (y,r)*(L.frozenRule y r).stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()))=_
  simp_rw [hRule]
  rfl

/-- Data-selected empirical regret after unconditional cap clipping; the
constant is the raw selected-regret constant and is independent of size. -/
theorem Learner.empiricalClipped_expected_regret_le (P : Instance n)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤1) (hM : P.expectedMaximum≤1/64)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) {lo : ℝ} (hlo : 0<lo) (hlh : lo≤1/4)
    (hRange : ∀ p,Z p∈Icc lo (1/4:ℝ)) :
    (∫ p,optimalScalarValue P 1 (Z p)-
      ((Learner.empiricalClipped ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)
      ∂(P.reservoirLaw k).prod ν)≤
      empiricalCandidateRegretConstant lo (1/4)*P.totalFirstMoment*(1+P.totalFirstMoment)/(k:ℝ) := by
  let L := Learner.empiricalClipped ν Z hZ
  let K := Learner.empiricalWithSelectedWeights Seed ν (fun _ => 1) Z measurable_const hZ
  have hP := P.integrable_maximum_of_bounded hcap
  have hL : Integrable (fun p : Reservoir n k × Seed => optimalScalarValue P 1 (Z p)-
      ((Learner.empiricalClipped ν Z hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)) ((P.reservoirLaw k).prod ν) :=
    L.integrable_selectedRegret P hP hZ (fun p => (hlo.trans_le (hRange p).1).le)
      (Filter.Eventually.of_forall (fun p => (hRange p).2))
  have hK : Integrable (fun p : Reservoir n k × Seed => optimalScalarValue P 1 (Z p)-
      ((Learner.empiricalWithSelectedWeights Seed ν (fun _ => 1) Z measurable_const hZ).frozenRandomizedPolicy p.1 p.2).scalarObjective P 1 (Z p)) ((P.reservoirLaw k).prod ν) :=
    K.integrable_selectedRegret P hP hZ (fun p => (hlo.trans_le (hRange p).1).le)
      (Filter.Eventually.of_forall (fun p => (hRange p).2))
  apply (integral_mono hL hK ?_).trans (Learner.empiricalSelectedScalar_expected_regret_le P hcap ν hZ hlo hlh hRange)
  rintro ⟨y,r⟩
  apply sub_le_sub_left
  rw [Learner.empiricalClipped_frozen_scalarObjective ν Z hZ y r (hlo.le.trans (hRange (y,r)).1) P,
    Learner.rawEmpirical_frozen_scalarObjective ν Z hZ y r (hlo.le.trans (hRange (y,r)).1) P]
  exact Instance.canonicalCapped_scalarObjective_ge (totalEmpiricalInstance y) P (totalEmpiricalInstance_integrable _) hP
    (hlo.trans_le (hRange (y,r)).1) (by linarith [(hRange (y,r)).2])

end ProphetSecretary.Model
