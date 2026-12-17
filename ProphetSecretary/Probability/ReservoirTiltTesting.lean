import ProphetSecretary.Probability.TrainingTiltTesting
import Mathlib.Probability.HasLaw

/-!
# The two-distribution testing bound on learner reservoirs

The measurable training-coordinate equivalence transports the complete
array inequality to the learner's row-indexed reservoir. An independent
auxiliary seed remains the same under both signs.
-/

open MeasureTheory Set
namespace ProphetSecretary.Probability
open ProphetSecretary.Model
variable {n k : ℕ} {Seed : Type*} [MeasurableSpace Seed]

theorem reservoirTilt_testing_le (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0)
    {t : ℝ} (ht : |t|≤1/4) (f : Reservoir n k × Seed → ℝ) (hf : Measurable f)
    {B : ℝ} (hBound : ∀ d,|f d|≤B) :
    let μp := ((P.likelihoodWidePath g hg hb hm t).reservoirLaw k).prod ν
    let μm := ((P.likelihoodWidePath g hg hb hm (-t)).reservoirLaw k).prod ν
    |((∫ d,f d ∂μp)-(∫ d,f d ∂μm))/2|≤Real.sqrt (trainingTiltHellingerSquared P g k t)*
      Real.sqrt (((∫ d,(f d)^2 ∂μp)+(∫ d,(f d)^2 ∂μm))/2) := by
  let e : (((Fin n × Fin k) → ℝ) × Seed) → Reservoir n k × Seed :=
    fun d => (reservoirCoordinates.symm d.1,d.2)
  let F := f ∘ e
  have he : Measurable e :=
    (reservoirCoordinates.symm.measurable.comp measurable_fst).prodMk measurable_snd
  let Pp := P.likelihoodWidePath g hg hb hm t
  let Pm := P.likelihoodWidePath g hg hb hm (-t)
  have hPp : MeasurePreserving e ((Pp.trainingCoordinateLaw k).prod ν) ((Pp.reservoirLaw k).prod ν) :=
    (Pp.reservoirCoordinates_symm_measurePreserving k).prod (MeasurePreserving.id ν)
  have hPm : MeasurePreserving e ((Pm.trainingCoordinateLaw k).prod ν) ((Pm.reservoirLaw k).prod ν) :=
    (Pm.reservoirCoordinates_symm_measurePreserving k).prod (MeasurePreserving.id ν)
  have h := trainingTilt_testing_le P ν g hg hb hm ht F (hf.comp he) (fun d => hBound _)
  have heP : (∫ d,F d ∂(Pp.trainingCoordinateLaw k).prod ν)=∫ d,f d ∂(Pp.reservoirLaw k).prod ν :=
    hPp.hasLaw.integral_comp hf.aestronglyMeasurable
  have heM : (∫ d,F d ∂(Pm.trainingCoordinateLaw k).prod ν)=∫ d,f d ∂(Pm.reservoirLaw k).prod ν :=
    hPm.hasLaw.integral_comp hf.aestronglyMeasurable
  have heP2 : (∫ d,(F d)^2 ∂(Pp.trainingCoordinateLaw k).prod ν)=∫ d,(f d)^2 ∂(Pp.reservoirLaw k).prod ν :=
    hPp.hasLaw.integral_comp (hf.pow_const 2).aestronglyMeasurable
  have heM2 : (∫ d,(F d)^2 ∂(Pm.trainingCoordinateLaw k).prod ν)=∫ d,(f d)^2 ∂(Pm.reservoirLaw k).prod ν :=
    hPm.hasLaw.integral_comp (hf.pow_const 2).aestronglyMeasurable
  change |((∫ d,F d ∂(Pp.trainingCoordinateLaw k).prod ν)-(∫ d,F d ∂(Pm.trainingCoordinateLaw k).prod ν))/2|≤
    Real.sqrt (trainingTiltHellingerSquared P g k t)*
      Real.sqrt (((∫ d,(F d)^2 ∂(Pp.trainingCoordinateLaw k).prod ν)+(∫ d,(F d)^2 ∂(Pm.trainingCoordinateLaw k).prod ν))/2) at h
  rw [heP,heM,heP2,heM2] at h
  exact h

end ProphetSecretary.Probability
