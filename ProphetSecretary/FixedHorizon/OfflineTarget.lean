import ProphetSecretary.FixedHorizon.TargetTransfer
import ProphetSecretary.FixedHorizon.ValidationMoments

/-! # The computed target on the validation experiment -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration Validation

variable {n m J : ℕ} [NeZero m] {T S : Type} [MeasurableSpace T] [MeasurableSpace S]
noncomputable section

abbrev Bank (J : ℕ) (T : Type) := Fin (J+1) → T

def bank (ν : Measure T) (J : ℕ) : Measure (Bank J T) :=
  Measure.pi (fun _ : Fin (J+1) => ν)

instance bank_prob (ν : Measure T) [IsProbabilityMeasure ν] : IsProbabilityMeasure (bank ν J) := by
  unfold bank
  infer_instance

abbrev Trial (n m J : ℕ) (T S : Type) := Offline n m (Bank J T) S

def first (x : Trial n m J T S) := (reservoirCoordinates x.1,x.2.1)

omit [NeZero m] in
lemma first_mp (P : Instance n) (ν : Measure T) (ξ : Measure S)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    MeasurePreserving first (Validation.law P (bank ν J) ξ m) (targetLaw P m J ν) := by
  letI := P.reservoirLaw_probability m
  exact (P.reservoirCoordinates_measurePreserving m).prod
    (measurePreserving_fst (μ := bank ν J) (ν := auxLaw P ξ m))

def scoreError (P : Instance n) (lo z : ℝ) (f : DiscreteTargetEstimator n m T)
    (x : Trial n m J T S) : ℝ :=
  targetSignedError P lo z (targetErrorBadEvent m (coordinateTargetQueryFailure lo (1/4) f)) (first x)

def penalty (lo : ℝ) (f : DiscreteTargetEstimator n m T) (x : Trial n m J T S) : ℝ :=
  targetPenalty lo f (first x)

def computed (lo : ℝ) (f : DiscreteTargetEstimator n m T) (x : Trial n m J T S) : ℝ :=
  computedDiscreteTarget lo (1/4) f x.1 x.2.1

def shiftedTarget (lo shift : ℝ) (f : DiscreteTargetEstimator n m T)
    (p : Reservoir n m × Bank J T) : ℝ :=
  computedDiscreteTarget lo (1/4) f p.1 p.2 - shift

lemma shifted_measurable (lo shift : ℝ) (f : DiscreteTargetEstimator n m T)
    (hf : Measurable (fun p : Reservoir n m × (ℝ × T) => f p.1 p.2.1 p.2.2)) :
    Measurable (shiftedTarget (J:=J) lo shift f) :=
  (measurable_computedDiscreteTarget lo (1/4) f hf measurable_fst measurable_snd).sub_const _

omit [MeasurableSpace S] [MeasurableSpace T] in
lemma computed_eq (lo : ℝ) (f : DiscreteTargetEstimator n m T) (x : Trial n m J T S) :
    computed lo f x = coordinateDiscreteTarget lo (1/4) f (first x) := by
  simp only [computed,coordinateDiscreteTarget,first,MeasurableEquiv.symm_apply_apply]

omit [MeasurableSpace S] [MeasurableSpace T] in
lemma penalty_bounds (lo : ℝ) (f : DiscreteTargetEstimator n m T) (x : Trial n m J T S) :
    penalty lo f x ∈ Icc (0:ℝ) 1 ∧
    (if calibratedCountCutoff m < empiricalPositiveCount (reservoirCoordinates x.1)
      then (1:ℝ) else 0) ≤ penalty lo f x := by
  unfold penalty targetPenalty first
  split
  · simp; split <;> norm_num
  · next h =>
    have he := (not_or.mp h).1
    simp only [mem_setOf_eq] at he
    simp [he]

structure TargetBounds {Ω : Type} [MeasurableSpace Ω] (D : Measure Ω)
    (ρ W B : Ω → ℝ) (Γ A E H : ℝ) : Prop where
  targetInt : Integrable ρ D
  signedInt : Integrable W D
  squaredInt : Integrable (fun x => W x^2) D
  flagInt : Integrable B D
  lower : H ≤ ∫ x,ρ x ∂D
  mean : (∫ x,W x ∂D) ≤ A
  square : (∫ x,W x^2 ∂D) ≤ E
  signed : ∀ x, ρ x ≤ Γ+W x
  above : ∀ x, optimalCompetitiveRatio-B x ≤ ρ x

set_option maxHeartbeats 800000 in
theorem target_on_trial (P : Instance n) (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1)
    (ν : Measure T) (ξ : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {lo z : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hm : 2 ≤ m)
    (hcount : P.positiveCount ≤ 2*Real.log (m:ℝ))
    (hJ : 0 < J) (hsize : (m:ℝ)*(1/4-lo) ≤ J)
    (f : DiscreteTargetEstimator n m T)
    (hf : Measurable (fun p : Reservoir n m × (ℝ × T) => f p.1 p.2.1 p.2.2))
    (hconf : TargetConfidence P ν lo J f)
    (hz : z ∈ Icc lo (1/4:ℝ)) (hmin : P.intervalScalarRatio lo (1/4) = P.durationScalarRatio z) :
    let D := Validation.law P (bank ν J) ξ m
    TargetBounds D (computed lo f) (scoreError P lo z f) (penalty lo f)
      (P.intervalScalarRatio lo (1/4))
      (targetSignedErrorMeanConstant lo (1/4)*(1+P.totalFirstMoment*(1+P.totalFirstMoment))/m)
      (targetSignedErrorSecondMomentConstant lo/m)
      ((∫ a, empiricalTarget lo (1/4) a ∂P.trainingCoordinateLaw m)-2/m) ∧
    (∫ x, penalty lo f x ∂D) ≤ 2/m := by
  have hp := first_mp (J:=J) (m:=m) P ν ξ
  have hP := P.integrable_maximum_of_bounded hc
  have hrange : ∀ j : Fin (J+1), 0 ≤ familyCoefficient lo (1/4) J j.val :=
    fun _ => hlo.le.trans (familyCoefficient_range hl _ _).1
  have hE := measurableSet_targetErrorBadEvent (measurableSet_coordinateTargetQueryFailure lo (1/4) f hf hrange)
  have hW := integrable_targetSignedError_pow P hP hlo hz.1 (bank ν J) hE 1
  simp only [pow_one] at hW
  have hW2 := integrable_targetSignedError_pow P hP hlo hz.1 (bank ν J) hE 2
  obtain ⟨hρ,hB,hb,hpoint,hlower⟩ := target_transfer P ν hlo hl hm hcount hJ hsize f hf hconf
  have h := coordinateDiscreteTarget_error_moments (J:=J) P hc hm hcount ν hlo hl hz f hf hconf
  have he := hp.hasLaw.integral_comp hρ.aestronglyMeasurable
  have heW := hp.hasLaw.integral_comp hW.aestronglyMeasurable
  have heW2 := hp.hasLaw.integral_comp hW2.aestronglyMeasurable
  have heB := hp.hasLaw.integral_comp hB.aestronglyMeasurable
  dsimp only
  simp_rw [show (computed (J:=J) (S:=S) lo f) = (coordinateDiscreteTarget lo (1/4) f) ∘ first
    from funext (computed_eq lo f)]
  exact ⟨⟨hp.integrable_comp_of_integrable hρ,hp.integrable_comp_of_integrable hW,
    hp.integrable_comp_of_integrable hW2,hp.integrable_comp_of_integrable hB,
    hlower.trans_eq he.symm,heW.trans_le h.1,heW2.trans_le h.2,
    fun x => by
      have hu := coordinateDiscreteTarget_error_dominates P hP hlo hl hz hmin hJ hsize f (first x)
      exact (sub_le_iff_le_add'.mp hu),fun x => hpoint (first x)⟩,heB.trans_le hb⟩

end
end ProphetSecretary.FixedHorizon
