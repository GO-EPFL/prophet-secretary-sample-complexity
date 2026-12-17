import ProphetSecretary.FixedHorizon.HybridAverage

/-! # Expected total potential loss at an arbitrary data-selected coefficient -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable section

variable {n k : ℕ} [NeZero k] {Seed : Type} [MeasurableSpace Seed]

def frozenRawCost (P : Instance n) (Z : Reservoir n k × Seed → ℝ) (p : Reservoir n k × Seed) :=
  rawCost P (totalEmpiricalInstance p.1) (Z p)

theorem selected_raw_cost (P : Instance n) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (ν : Measure Seed) [IsProbabilityMeasure ν] {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hRange : ∀ p, Z p ∈ Icc lo hi) :
    let D := (P.reservoirLaw k).prod ν
    Integrable (frozenRawCost P Z) D ∧
      (∫ p, frozenRawCost P Z p ∂D) ≤
        empiricalCandidateRegretConstant lo hi * P.totalFirstMoment*(1+P.totalFirstMoment)/(k:ℝ) := by
  have hz (p) : Z p ∈ Icc (0:ℝ) hi := ⟨hlo.le.trans (hRange p).1,(hRange p).2⟩
  have hP := P.integrable_maximum_of_bounded hcap
  let e := (reservoirCoordinates (n:=n) (k:=k)).prodCongr (MeasurableEquiv.refl Seed)
  let D := (P.reservoirLaw k).prod ν
  let μ := (P.trainingCoordinateLaw k).prod ν
  have hp : MeasurePreserving e D μ :=
    (P.reservoirCoordinates_measurePreserving k).prod (MeasurePreserving.id ν)
  let f := fun q => ∑ i, selectedCandidateContribution P Z i q
  have hI (i : Fin n) := integrable_selectedCandidateContribution P hcap hZ hz i ν
  have hf : Integrable f μ := integrable_finsetSum _ (fun i _ => hI i)
  have heq : frozenRawCost P Z = f ∘ e := by
    funext p
    unfold frozenRawCost rawCost f
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hm := (empirical_candidateMean_integral_otherClocks P hP (reservoirCoordinates p.1)
      (hz p).1 i).2
    simp only [MeasurableEquiv.symm_apply_apply] at hm
    exact (rawLoss_integral P _ hP (totalEmpiricalInstance_integrable p.1) (hz p).1 i).2.trans hm
  rw [heq]
  refine ⟨hp.integrable_comp_of_integrable hf, ?_⟩
  refine (hp.hasLaw.integral_comp hf.aestronglyMeasurable).trans_le ?_
  unfold f μ
  rw [integral_finsetSum _ (fun i _ => hI i)]
  calc
    _ ≤ ∑ i : Fin n, empiricalCandidateRegretConstant lo hi*(1+P.totalFirstMoment)*
        (∫ x, x ∂P.law i)/(k:ℝ) :=
      Finset.sum_le_sum fun i _ =>
        integral_selectedCandidateContribution_rate_full P hcap hZ hlo hlh hRange i ν
    _ = ∑ i : Fin n, (empiricalCandidateRegretConstant lo hi*(1+P.totalFirstMoment)/(k:ℝ))*
        (∫ x, x ∂P.law i) := Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [←Finset.mul_sum]; unfold Instance.totalFirstMoment; ring

end

end ProphetSecretary.FixedHorizon
