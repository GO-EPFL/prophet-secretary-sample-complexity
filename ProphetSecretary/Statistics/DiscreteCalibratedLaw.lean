import ProphetSecretary.Statistics.DiscreteCalibratedLearner
import ProphetSecretary.Probability.ProductRegrouping

/-!
# Independence in the discrete two-block experiment

Disjoint training coordinates give the first empirical block and iid
validation offer vectors. Each validation vector receives independent
clocks, query seeds and one comparison coin. Online query randomness
remains independent of the whole preparation.
-/

open MeasureTheory
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type} [MeasurableSpace TSeed] [MeasurableSpace PSeed]

def discreteValidationWorlds (v : Fin m → Fin n → ℝ) (a : DiscreteValidationAux n m J PSeed) :
    Fin m → World n (PolicyQueryArray n J PSeed) × ℝ :=
  fun j => ((v j,(a j).1,(a j).2.1),(a j).2.2)

lemma discreteValidationWorlds_measurePreserving (P : Instance n) (νP : Measure PSeed) [IsProbabilityMeasure νP] :
    MeasurePreserving (fun p => discreteValidationWorlds p.1 p.2)
      ((Measure.pi (fun _ : Fin m => P.valuesLaw)).prod
        (Measure.pi (fun _ : Fin m => (Instance.clocksLaw n).prod
          ((policyQueryArrayLaw (n := n) (J := J) νP).prod Instance.uniformClock))))
      (Measure.pi (fun _ : Fin m => (P.worldLaw (policyQueryArrayLaw (J := J) νP)).prod Instance.uniformClock)) := by
  let A := P.valuesLaw
  let B := Instance.clocksLaw n
  let C := policyQueryArrayLaw (n := n) (J := J) νP
  let D := Instance.uniformClock
  have hZip := (measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ)
    ((Fin n → ℝ) × (PolicyQueryArray n J PSeed × ℝ)) (Fin m)
    (fun _ => A) (fun _ => B.prod (C.prod D))).symm
      (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have h1 := (measurePreserving_prodAssoc A B (C.prod D)).symm MeasurableEquiv.prodAssoc
  have h2 := (measurePreserving_prodAssoc (A.prod B) C D).symm MeasurableEquiv.prodAssoc
  have h3 := (measurePreserving_prodAssoc A B C).prod (MeasurePreserving.id D)
  have hEach := h3.comp (h2.comp h1)
  exact (measurePreserving_pi _ _ (fun _ : Fin m => hEach)).comp hZip

def discreteCalibratedExperiment (p : Reservoir n (2*m) × DiscreteCalibratedSeed n m J TSeed PSeed) :
    (((Fin n × Fin m) → ℝ) × (Fin (J+1) → TSeed)) ×
      ((Fin m → World n (PolicyQueryArray n J PSeed) × ℝ) × PolicyQueryArray n J PSeed) :=
  let data := trainingAndValidation p.1
  ((data.1,p.2.1),(discreteValidationWorlds data.2 p.2.2.1,p.2.2.2))

/-- Exact product-law decomposition of all training and auxiliary
randomness; no independence of the prepared policy is assumed. -/
theorem discreteCalibratedExperiment_measurePreserving (P : Instance n)
    (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    MeasurePreserving (discreteCalibratedExperiment (n := n) (m := m) (J := J))
      ((P.reservoirLaw (2*m)).prod (discreteCalibratedSeedLaw νT νP))
      (((P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => νT))).prod
        ((Measure.pi (fun _ : Fin m => (P.worldLaw (policyQueryArrayLaw (J := J) νP)).prod Instance.uniformClock)).prod
          (policyQueryArrayLaw (n := n) (J := J) νP))) := by
  let A := P.trainingCoordinateLaw m
  let B := Measure.pi (fun _ : Fin m => P.valuesLaw)
  let C := Measure.pi (fun _ : Fin (J+1) => νT)
  let D := Measure.pi (fun _ : Fin m => (Instance.clocksLaw n).prod
    ((policyQueryArrayLaw (n := n) (J := J) νP).prod Instance.uniformClock))
  let E := policyQueryArrayLaw (n := n) (J := J) νP
  have hData := (trainingAndValidation_measurePreserving (m := m) P).prod
    (MeasurePreserving.id (discreteCalibratedSeedLaw (n := n) (m := m) (J := J) νT νP))
  have hShuffle := productPairShuffle_measurePreserving A B C (D.prod E)
  have hAssoc := (MeasurePreserving.id (A.prod C)).prod
    ((measurePreserving_prodAssoc B D E).symm MeasurableEquiv.prodAssoc)
  have hJoin := (MeasurePreserving.id (A.prod C)).prod
    ((discreteValidationWorlds_measurePreserving (m := m) (J := J) P νP).prod (MeasurePreserving.id E))
  exact hJoin.comp (hAssoc.comp (hShuffle.comp hData))

end ProphetSecretary.Statistics.Calibration
