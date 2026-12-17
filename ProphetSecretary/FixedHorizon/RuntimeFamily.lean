import ProphetSecretary.FixedHorizon.UpperSelected
import ProphetSecretary.Statistics.DiscreteKeyParameters
import ProphetSecretary.Statistics.DiscreteTargetMoments

/-! # A common random trajectory for every coefficient on the grid

The branch and mixture draws are shared across the grid. At a fixed
arrival the chosen offset is therefore the same for every grid point.
The callback only sees the available history.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}

abbrev RunSeed (n J : ℕ) (S : Type) := (PolicyQueryArray n J S × ℝ) × ℝ

def runLaw [MeasurableSpace S] (ν : Measure S) : Measure (RunSeed n J S) :=
  ((policyQueryArrayLaw ν).prod Instance.uniformClock).prod Instance.uniformClock

instance [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (runLaw (n:=n) (J:=J) ν) := by unfold runLaw; infer_instance

def coins (r : RunSeed n J S) : (Unit × ℝ) × ℝ := (((),r.1.2),r.2)

def offset (d s width mix : ℝ) (r : (Unit × ℝ) × ℝ) (t : ℝ) (H : History n) : ℝ :=
  if r.2 < mix then
    if t ≤ s then 0 else if r.1.2 ≤ plusProbability width (countAtSplit s H) then d else -d
  else 0

lemma offset_cases (d s width mix : ℝ) (r : (Unit × ℝ) × ℝ) (t : ℝ) (H : History n) :
    offset d s width mix r t H = 0 ∨ offset d s width mix r t H = d ∨
      offset d s width mix r t H = -d := by
  unfold offset
  split_ifs <;> simp

def family (lo d s width mix : ℝ) (estimate : ContinuationEstimator n m S) (j : Fin (J+1)) :
    Policy (Reservoir n m × RunSeed n J S) n where
  decide r t i x H :=
    let a := offset d s width mix (coins r.2) t H
    (discreteFamilyPolicy (lo+a) (1/4+a) estimate j).decide (r.1,r.2.1.1) t i x H

lemma family_accepts_cap (lo d s width mix : ℝ) (estimate : ContinuationEstimator n m S)
    (j : Fin (J+1)) (r) (t) (i) (H) :
    (family lo d s width mix estimate j).decide r t i 1 H = true := by simp [family]

lemma family_rejects_zero (lo d s width mix : ℝ) (estimate : ContinuationEstimator n m S)
    (j : Fin (J+1)) (r) (t) (i) (H) :
    (family lo d s width mix estimate j).decide r t i 0 H = false := by simp [family]

lemma family_mono {lo : ℝ} (hlo : lo ≤ 1/4) (d s width mix : ℝ)
    (estimate : ContinuationEstimator n m S) (j k : Fin (J+1)) (hjk : j ≤ k)
    (r : Reservoir n m × RunSeed n J S) (x u : Fin n → ℝ) :
    (family lo d s width mix estimate j).stoppingTime r Finset.univ x u ≤
      (family lo d s width mix estimate k).stoppingTime r Finset.univ x u := by
  apply Policy.stoppingTime_le_of_action_imp
  intro i _ ha
  let H := history Finset.univ x u (u i)
  let a := offset d s width mix (coins r.2) (u i) H
  have ho : lo+a ≤ 1/4+a := by linarith
  have h := familyThreshold_mono ho estimate hjk (calibratedReservoir r.1,r.2.1.1) (u i) i H
  simp only [Policy.action, family, discreteFamilyPolicy, cappedHistoryThresholdPolicy,
    decide_eq_true_eq] at ha ⊢
  exact ha.imp_right (fun h' => ⟨h'.1,h.trans h'.2⟩)

lemma family_shift (lo a : ℝ) (J j : ℕ) :
    familyCoefficient (lo+a) (1/4+a) J j = familyCoefficient lo (1/4) J j + a := by
  unfold familyCoefficient
  ring

variable [MeasurableSpace S]

set_option maxHeartbeats 1500000 in
lemma family_measurable (lo d s width mix : ℝ) (estimate : ContinuationEstimator n m S)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × S))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) (j : Fin (J+1)) :
    (family lo d s width mix estimate j).IsMeasurable := by
  let Ω := (Reservoir n m × RunSeed n J S) × (ℝ × Fin n × ℝ × History n)
  let F (a : ℝ) (q : Ω) := (discreteFamilyPolicy (lo+a) (1/4+a) estimate j).decide
    (q.1.1,q.1.2.1.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hf (a : ℝ) : Measurable (F a) :=
    (discreteFamilyPolicy_isMeasurable (lo+a) (1/4+a) estimate he j).comp
      (show Measurable (fun q : Ω => ((q.1.1,q.1.2.1.1),q.2)) by fun_prop)
  have hm : MeasurableSet {q : Ω | q.1.2.2 < mix} := measurableSet_lt (by fun_prop) measurable_const
  have ht : MeasurableSet {q : Ω | q.2.1 ≤ s} := measurableSet_le (by fun_prop) measurable_const
  have hh : Measurable (fun q : Ω => q.2.2.2.2) := by fun_prop
  have hc : MeasurableSet {q : Ω | q.1.2.1.2 ≤ plusProbability width (countAtSplit s q.2.2.2.2)} :=
    measurableSet_le (by fun_prop) ((plusProbability_measurable width).comp
      ((measurable_countAtSplit s).comp hh))
  have h : Measurable (fun q : Ω => if q.1.2.2 < mix then
      if q.2.1 ≤ s then F 0 q else if q.1.2.1.2 ≤ plusProbability width (countAtSplit s q.2.2.2.2)
        then F d q else F (-d) q else F 0 q) :=
    Measurable.ite hm (Measurable.ite ht (hf 0) (Measurable.ite hc (hf d) (hf (-d)))) (hf 0)
  change Measurable (fun q : Ω => F (offset d s width mix (coins q.1.2) q.2.1 q.2.2.2.2) q)
  convert h using 1
  funext q
  simp only [offset,coins]
  split_ifs <;> rfl

lemma coins_preserving (ν : Measure S) [IsProbabilityMeasure ν] :
    MeasurePreserving (coins (n:=n) (J:=J)) (runLaw ν) (coinLaw.prod Instance.uniformClock) := by
  have hu : MeasurePreserving (fun _ : PolicyQueryArray n J S => ())
      (policyQueryArrayLaw ν) (Measure.dirac ()) := by
    refine ⟨measurable_const,?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  exact (hu.prod (MeasurePreserving.id Instance.uniformClock)).prod
    (MeasurePreserving.id Instance.uniformClock)

end

end ProphetSecretary.FixedHorizon.Runtime
