import ProphetSecretary.FixedHorizon.ValidationLearner
import ProphetSecretary.Probability.ProductRegrouping
import ProphetSecretary.Model.LearnerReachConditioning

/-! # The independent experiment underlying the two-block learner -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

abbrev Raw (n m : ℕ) (T S : Type) := Reservoir n m × T × (Fin m → World n S × ℝ)
abbrev Offline (n m : ℕ) (T S : Type) := Reservoir n m × T × Data n m S

def law (P : Instance n) (νT : Measure T) (ν : Measure S) (m : ℕ) :
    Measure (Offline n m T S) := (P.reservoirLaw m).prod (νT.prod (auxLaw P ν m))

def rawLaw (P : Instance n) (νT : Measure T) (ν : Measure S) (m : ℕ) :
    Measure (Raw n m T S) :=
  (P.reservoirLaw m).prod (νT.prod (Measure.pi (fun _ : Fin m => (P.worldLaw ν).prod Instance.uniformClock)))

instance law_probability (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν] : IsProbabilityMeasure (law P νT ν m) := by
  letI := P.reservoirLaw_probability m
  unfold law
  infer_instance

instance rawLaw_probability (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν] : IsProbabilityMeasure (rawLaw P νT ν m) := by
  letI := P.reservoirLaw_probability m
  unfold rawLaw
  infer_instance

def erase (w : Offline n m T S) : Raw n m T S :=
  (w.1,w.2.1,fun i => (w.2.2 i).1)

def unpack (w : Reservoir n (2*m) × Seed n m T S) : Raw n m T S × S :=
  let a := trainingAndValidation w.1
  ((reservoirCoordinates.symm a.1,w.2.1,profiles a.2 w.2.2.1),w.2.2.2)

lemma erase_mp (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν] :
    MeasurePreserving (erase (m:=m)) (law P νT ν m) (rawLaw P νT ν m) := by
  letI := P.reservoirLaw_probability m
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    (measurePreserving_pi _ _ (fun _ : Fin m => measurePreserving_fst)))

lemma profiles_mp (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p => profiles p.1 p.2)
      ((Measure.pi (fun _ : Fin m => P.valuesLaw)).prod
        (Measure.pi (fun _ : Fin m => ((Instance.clocksLaw n).prod ν).prod Instance.uniformClock)))
      (Measure.pi (fun _ : Fin m => (P.worldLaw ν).prod Instance.uniformClock)) := by
  let B := (Instance.clocksLaw n).prod ν
  have hzip := (measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ)
    (((Fin n → ℝ) × S) × ℝ) (Fin m) (fun _ => P.valuesLaw)
    (fun _ => B.prod Instance.uniformClock)).symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have ha := (measurePreserving_prodAssoc P.valuesLaw B Instance.uniformClock).symm MeasurableEquiv.prodAssoc
  exact (measurePreserving_pi _ _ (fun _ : Fin m => ha)).comp hzip

lemma unpack_mp (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν] :
    MeasurePreserving (unpack (m:=m)) ((P.reservoirLaw (2*m)).prod (seedLaw νT ν n m))
      ((rawLaw P νT ν m).prod ν) := by
  let A := P.reservoirLaw m
  let B := Measure.pi (fun _ : Fin m => P.valuesLaw)
  let C := Measure.pi (fun _ : Fin m => ((Instance.clocksLaw n).prod ν).prod Instance.uniformClock)
  let D := Measure.pi (fun _ : Fin m => (P.worldLaw ν).prod Instance.uniformClock)
  letI := P.reservoirLaw_probability m
  have h1 := ((P.reservoirCoordinates_symm_measurePreserving m).prod (MeasurePreserving.id B)).comp
    (trainingAndValidation_measurePreserving (m:=m) P)
  have h2 := h1.prod (MeasurePreserving.id (seedLaw νT ν n m))
  have h3 := productPairShuffle_measurePreserving A B νT (C.prod ν)
  have h4 := (MeasurePreserving.id (A.prod νT)).prod
    ((measurePreserving_prodAssoc B C ν).symm MeasurableEquiv.prodAssoc)
  have h5 := (MeasurePreserving.id (A.prod νT)).prod
    ((profiles_mp (m:=m) P ν).prod (MeasurePreserving.id ν))
  have h6 := (measurePreserving_prodAssoc (A.prod νT) D ν).symm MeasurableEquiv.prodAssoc
  have h7 := (measurePreserving_prodAssoc A νT D).prod (MeasurePreserving.id ν)
  exact h7.comp (h6.comp (h5.comp (h4.comp (h3.comp h2))))

lemma tags_mem (P : Instance n) (νT : Measure T) (ν : Measure S)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure ν] :
    ∀ᵐ w ∂law P νT ν m, ∀ l,(w.2.2 l).2 ∈ Icc (0:ℝ) 1 := by
  letI := P.reservoirLaw_probability m
  have hp : MeasurePreserving (fun z : Data n m S => fun i => (z i).2)
      (auxLaw P ν m) (Instance.clocksLaw m) := measurePreserving_pi _ _ (fun _ => measurePreserving_snd)
  have h : MeasurePreserving (fun w : Offline n m T S => w.2.2) (law P νT ν m) (auxLaw P ν m) :=
    measurePreserving_snd.comp measurePreserving_snd
  exact (hp.comp h).quasiMeasurePreserving.ae (Instance.clocks_mem_unitInterval (n:=m))

end

end ProphetSecretary.FixedHorizon.Validation
