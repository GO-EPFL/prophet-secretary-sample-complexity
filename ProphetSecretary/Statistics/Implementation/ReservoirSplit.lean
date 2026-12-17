import ProphetSecretary.Statistics.ResponseTrainingSplit

/-! # Splitting an independent training reservoir into two blocks -/

open MeasureTheory
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

noncomputable def outerReservoirSplit (n h d : ℕ) :
    Reservoir n (h+d) ≃ᵐ (Reservoir n h × Reservoir n d) :=
  (responseTrainingSplit n h d).trans
    ((reservoirCoordinates (n:=n) (k:=h)).symm.prodCongr (MeasurableEquiv.refl (Reservoir n d)))

lemma outerReservoirSplit_measurePreserving {n : ℕ} (P : Instance n) (h d : ℕ) :
    MeasurePreserving (outerReservoirSplit n h d) (P.reservoirLaw (h+d))
      ((P.reservoirLaw h).prod (P.reservoirLaw d)) :=
  ((P.reservoirCoordinates_symm_measurePreserving h).prod (MeasurePreserving.id _)).comp
    (responseTrainingSplit_measurePreserving P h d)


end ProphetSecretary.Statistics.Calibration
