import ProphetSecretary.FixedHorizon.NumericalData
import ProphetSecretary.FixedHorizon.Performance

/-! # Observable statistics for the two-block implementation -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration Validation

noncomputable section
variable {n m J : ℕ} [NeZero n] [NeZero m] {T S : Type} [MeasurableSpace T] [MeasurableSpace S]

variable (P : Instance n) (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1)
  (hM : P.expectedMaximum ≤ 1/64) (hm : 2 ≤ m) (hcount : P.positiveCount ≤ 2*Real.log (m:ℝ))
  (ν : Measure T) (ξ : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {lo d p shift : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hd : 0 ≤ d) (hd' : d ≤ lo/8)
  (hp : p ∈ Icc (0:ℝ) 1) (hs : shift ∈ Ico (0:ℝ) (1/2)) (s width : ℝ)
  (f : DiscreteTargetEstimator n m T)
  (hf : Measurable (fun p : Reservoir n m × (ℝ × T) => f p.1 p.2.1 p.2.2))
  (u : ContinuationEstimator n m S)
  (hu : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × S))) =>
    u p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  (hJ : 0 < J) (hsize : (m:ℝ)*n*(1/4-lo) ≤ J)
  (hfC : TargetConfidence P ν lo J f)
  (huC : ∀ q : Reservoir n m, (∀ i l,q i l ∈ Icc (0:ℝ) 1) → confidence ξ lo u J q)

local notation "F" => Runtime.family (J:=J) lo d s width p u
local notation "y" => shiftedTarget (J:=J) lo shift f
local notation "Ξ" => Runtime.runLaw (n:=n) (J:=J) ξ
local notation "D" => Validation.law P (bank ν J) Ξ m
local notation "Ω" => Trial n m J T (Runtime.RunSeed n J S)
local notation "Z" => coefficient F y (grid lo J)
local notation "R" => (fun w : Ω => reward P Ξ F (Prod.fst w) (selected F y w))
local notation "U" => (fun w : Ω => duration P Ξ F (Prod.fst w) (selected F y w))

local notation "Q" => (fun i (w : Ω) => reach P Ξ F (Prod.fst w) (selected F y w) i)

include hc hM hm hcount hlo hl hd hd' hp hf hu hJ hsize hfC huC hs in
set_option maxHeartbeats 2000000 in
theorem trial_payoffs :
    (∫ w, loss P Z R U w ∂D) ≤ risk lo P.totalFirstMoment m p d ∧
    ∀ i : Fin n, ∀ᵐ w ∂D, U w+p*frozenGain P i Z d s width w-18/m-2*penalty lo f w ≤ Q i w := by
  letI := P.reservoirLaw_probability m
  have hP := P.integrable_maximum_of_bounded hc
  obtain ⟨z,hz,hmin,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hl
  have hdata := numerical_data P hc hM hm hcount ν ξ hlo hl hd hd' hp hs s width f hf u hu hJ
    hsize hfC huC hz hmin
  let ν₀ := (bank ν J).prod (auxLaw P Ξ m)
  have hfit := selected_mixed_regret P hc hM ν₀ hdata.selected hlo hl hdata.range
    hd hd' hp s width
  have hcut := calibratedCountCutoff_ge_four_log (m:=m) (by omega)
  have hpc : P.positiveCount ≤ calibratedCountCutoff m := by
    linarith only [hcount,hcut,show 0 ≤ P.positiveCount from P.tailCount_nonnegative 0]
  have hmap : MeasurePreserving (Prod.fst : Ω → Reservoir n m) D (P.reservoirLaw m) :=
    measurePreserving_fst
  have hgood := hmap.quasiMeasurePreserving.ae (reservoir_unit P hc)
  have hx (w : Ω) (hq : ∀ i l, w.1 i l ∈ Icc (0:ℝ) 1) :
      loss P Z R U w ≤ frozenMixedRegret P Z d s width p w + 18*(1/(m:ℝ)) + 2*penalty lo f w ∧
      ∀ i : Fin n, U w+p*frozenGain P i Z d s width w-18/m-2*penalty lo f w ≤ Q i w := by
    have h := numerical_payoffs P hc ξ hlo hl hd (by linarith) hp s width u hu y w
      (fun i l => (hq i l).1) hpc (huC w.1 hq)
    have hflag := (penalty_bounds lo f w).2
    have hneq : 18/(m:ℝ) = 18*(1/(m:ℝ)) := by ring
    dsimp only at h ⊢
    constructor
    · unfold loss
      linarith only [h.1,hflag,hneq]
    · intro i
      linarith only [h.2 i,hflag]
  refine ⟨?_,fun i => hgood.mono fun w hw => (hx w hw).2 i⟩
  have hr := loss_integrable P hP D hlo hdata.selected hdata.range hdata.reward hdata.duration
  exact combine_regret D hr hfit.1 hdata.target.flagInt hfit.2
    (hdata.flagMean.trans_eq (by ring : 2/(m:ℝ)=2*(1/m))) (hgood.mono fun w hw => (hx w hw).1)

end
end ProphetSecretary.FixedHorizon
