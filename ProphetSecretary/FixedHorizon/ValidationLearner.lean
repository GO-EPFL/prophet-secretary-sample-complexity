import ProphetSecretary.Statistics.PremiumMean
import ProphetSecretary.FixedHorizon.UpperRank
import ProphetSecretary.Statistics.CalibratedDurationCurve
import ProphetSecretary.Statistics.CalibratedTrainingBlocks
import ProphetSecretary.Model.ComputedSampling

/-! # Choosing a policy by validation on a second sample block

Every profile uses one set of clocks, a shared policy seed and a comparison
coin. A fresh policy seed is used online. The target may depend on the
first sample block and its own independent randomness.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

abbrev Family (n m J : ℕ) (S : Type) :=
  Fin (J+1) → Policy (Reservoir n m × S) n

abbrev Aux (n m : ℕ) (S : Type) := Fin m → ((Fin n → ℝ) × S) × ℝ
abbrev Seed (n m : ℕ) (T S : Type) := T × Aux n m S × S
abbrev Data (n m : ℕ) (S : Type) := Fin m → (World n S × ℝ) × ℝ

def seedLaw (νT : Measure T) (ν : Measure S) (n m : ℕ) : Measure (Seed n m T S) :=
  νT.prod ((Measure.pi (fun _ : Fin m =>
    ((Instance.clocksLaw n).prod ν).prod Instance.uniformClock)).prod ν)

instance seedLaw_probability (νT : Measure T) (ν : Measure S) [IsProbabilityMeasure νT]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (seedLaw νT ν n m) := by
  unfold seedLaw
  infer_instance

def auxLaw (P : Instance n) (ν : Measure S) (m : ℕ) : Measure (Data n m S) :=
  Measure.pi (fun _ : Fin m => ((P.worldLaw ν).prod Instance.uniformClock).prod Instance.uniformClock)

instance auxLaw_probability (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (auxLaw P ν m) := by unfold auxLaw; infer_instance

def times (F : Family n m J S) (q : Reservoir n m) (ω : World n S) (j : Fin (J+1)) : ℝ :=
  (F j).stoppingTime (q,ω.2.2) Finset.univ ω.1 (fun i => unitRamp (ω.2.1 i))

def duration (P : Instance n) (ν : Measure S) (F : Family n m J S)
    (q : Reservoir n m) (j : Fin (J+1)) : ℝ :=
  ∫ ω, times F q ω j ∂P.worldLaw ν

def categories (F : Family n m J S) (q : Reservoir n m)
    (v : Fin m → World n S × ℝ) : Fin m → Fin (J+2) :=
  fun l => orderedDurationIndex (times F q (v l).1) (v l).2

def selected (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (w : Reservoir n m × T × Data n m S) : Fin (J+1) :=
  discreteSelectedPolicyIndex (categories F w.1 (fun l => (w.2.2 l).1)) (target (w.1,w.2.1))

def coefficient (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (grid : Fin (J+1) → ℝ) (w : Reservoir n m × T × Data n m S) :=
  grid (selected F target w)

def profiles (v : Fin m → Fin n → ℝ) (a : Aux n m S) : Fin m → World n S × ℝ :=
  fun l => ((v l,(a l).1),(a l).2)

def prepare (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (w : Reservoir n (2*m) × Seed n m T S) : Reservoir n m × Fin (J+1) :=
  let a := trainingAndValidation w.1
  let q := reservoirCoordinates.symm a.1
  (q, discreteSelectedPolicyIndex (categories F q (profiles a.2 w.2.2.1)) (target (q,w.2.1)))

def samplePolicy (F : Family n m J S) (target : Reservoir n m × T → ℝ) :
    Policy (Reservoir n (2*m) × Seed n m T S) n where
  decide w t i x H :=
    let a := prepare F target w
    (F a.2).decide (a.1,w.2.2.2) t i x H

omit [MeasurableSpace S] in
lemma times_range (F : Family n m J S) (q : Reservoir n m) (ω : World n S) (j : Fin (J+1)) :
    times F q ω j ∈ Icc (0:ℝ) 1 :=
  ⟨Policy.stoppingTime_nonneg _ _ _ _ _ (fun _ => (unitRamp_range _).1),
   Policy.stoppingTime_le_one _ _ _ _ _⟩

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_times (F : Family n m J S) (hF : ∀ j, (F j).IsMeasurable)
    {q : Ω → Reservoir n m} {w : Ω → World n S} (hq : Measurable q) (hw : Measurable w)
    (j : Fin (J+1)) : Measurable (fun p => times F (q p) (w p) j) :=
  (F j).measurable_stoppingTime (hF j) (hq.prodMk hw.snd.snd)
    (fun i => (measurable_pi_apply i).comp hw.fst)
    (fun i => continuous_unitRamp.measurable.comp ((measurable_pi_apply i).comp hw.snd.fst))
    Finset.univ

lemma measurable_categories (F : Family n m J S) (hF : ∀ j, (F j).IsMeasurable)
    {q : Ω → Reservoir n m} {v : Ω → Fin m → World n S × ℝ}
    (hq : Measurable q) (hv : Measurable v) :
    Measurable (fun p => categories F (q p) (v p)) := by
  apply measurable_pi_lambda
  intro l
  exact measurable_orderedDurationIndex (Ω := Ω) (J := J)
    (t := fun p => times F (q p) (v p l).1) (u := fun p => (v p l).2)
    (measurable_times F hF hq ((measurable_pi_apply l).comp hv).fst)
    ((measurable_pi_apply l).comp hv).snd

lemma measurable_selected (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target) :
    Measurable (selected F target) := by
  let A := Reservoir n m × T × Data n m S
  have hv : Measurable (fun p : A => fun l => (p.2.2 l).1) :=
    measurable_pi_lambda _ fun l => ((measurable_pi_apply l).comp measurable_snd.snd).fst
  have hsel := (measurable_discreteSelectedPolicyIndex (J:=J) (m:=m)).comp
    ((measurable_categories F hF (q:=Prod.fst) measurable_fst hv).prodMk
      (ht.comp (measurable_fst.prodMk measurable_snd.fst)))
  convert hsel using 1
  funext w
  rfl

lemma measurable_coefficient (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target) (grid : Fin (J+1) → ℝ) :
    Measurable (coefficient F target grid) :=
  (measurable_of_finite grid).comp (measurable_selected F target hF ht)

lemma measurable_prepare (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target) :
    Measurable (prepare F target) := by
  let A := Reservoir n (2*m) × Seed n m T S
  have h := (trainingAndValidation_measurePreserving (m := m) (zeroInstance n)).measurable.comp
    (measurable_fst : Measurable (Prod.fst : A → Reservoir n (2*m)))
  have hq := reservoirCoordinates.symm.measurable.comp h.fst
  have hv : Measurable (fun p : A => profiles (trainingAndValidation p.1).2 p.2.2.1) := by
    apply measurable_pi_lambda
    intro j
    have hm : Measurable (fun p : A => p.2.2.1 j) := by fun_prop
    exact (((measurable_pi_apply j).comp h.snd).prodMk hm.fst).prodMk hm.snd
  have hp := hq.prodMk ((measurable_discreteSelectedPolicyIndex (J:=J) (m:=m)).comp
    ((measurable_categories F hF hq hv).prodMk (ht.comp (hq.prodMk measurable_snd.fst))))
  convert hp using 1
  funext w
  rfl

lemma samplePolicy_measurable (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target) :
    (samplePolicy F target).IsMeasurable := by
  let Ω := (Reservoir n (2*m) × Seed n m T S) × (ℝ × Fin n × ℝ × History n)
  let E := (Reservoir n m × S) × (ℝ × Fin n × ℝ × History n)
  have hp : Measurable (fun p : Ω => prepare F target p.1) :=
    (measurable_prepare F target hF ht).comp measurable_fst
  have he : Measurable (fun p : Fin (J+1) × E =>
      (F p.1).decide p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
    measurable_from_prod_countable_right hF
  exact he.comp (hp.snd.prodMk ((hp.fst.prodMk (measurable_fst.snd.snd.snd)).prodMk measurable_snd))

def learner (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target)
    (νT : Measure T) (ν : Measure S) [IsProbabilityMeasure νT] [IsProbabilityMeasure ν] :
    Learner n (2*m) :=
  Learner.ofComputedSamplePolicy _ (seedLaw νT ν n m) (samplePolicy F target)
    (samplePolicy_measurable F target hF ht)

theorem learner_decide (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target)
    (νT : Measure T) (ν : Measure S) [IsProbabilityMeasure νT] [IsProbabilityMeasure ν]
    (q : Reservoir n (2*m)) (r : Seed n m T S) (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (learner F target hF ht νT ν).policy.decide (q,r) t i x H =
      (samplePolicy F target).decide (q,r) t i x H :=
  Learner.ofComputedSamplePolicy_decide _ _ _ _ q r t i x H

theorem learner_requests (F : Family n m J S) (target : Reservoir n m × T → ℝ)
    (hF : ∀ j,(F j).IsMeasurable) (ht : Measurable target)
    (νT : Measure T) (ν : Measure S) [IsProbabilityMeasure νT] [IsProbabilityMeasure ν]
    (q : Reservoir n (2*m)) (r : Seed n m T S) (i : Fin n) :
    requests (trainingTranscript (learner F target hF ht νT ν).request r q) i = 2*m :=
  Learner.ofComputedSamplePolicy_requests_eq _ _ _ _ q r i

end

end ProphetSecretary.FixedHorizon.Validation
