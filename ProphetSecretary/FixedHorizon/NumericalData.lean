import ProphetSecretary.FixedHorizon.TrialEstimates
import ProphetSecretary.FixedHorizon.ValidationNumerical
import ProphetSecretary.FixedHorizon.ValidationCap
import ProphetSecretary.FixedHorizon.RuntimeLearner
import ProphetSecretary.FixedHorizon.HybridRegret

/-! # Calibration data from the executed numerical rule

All quantities are evaluated on the same training experiment. The query
bank for validation is independent of the fresh bank used online.
-/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration Validation

noncomputable section

variable {n m J : ℕ} [NeZero n] [NeZero m] {T S : Type} [MeasurableSpace T] [MeasurableSpace S]

omit [NeZero n] [NeZero m] in
lemma reservoir_unit (P : Instance n) (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1) :
    ∀ᵐ q ∂P.reservoirLaw m, ∀ i l, q i l ∈ Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro l
  exact (P.reservoir_coordinate_measurePreserving m i l).quasiMeasurePreserving.ae
    ((P.nonnegative i).and (hc i))

def stepError (lo : ℝ) := 24+6/lo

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

include hs in
omit [NeZero n] [MeasurableSpace T] in
lemma shifted_range (q : Reservoir n m × Bank J T) : shiftedTarget lo shift f q ∈ Ioc (0:ℝ) 1 :=
  let h := Runtime.target_range lo hs f q
  ⟨h.1,h.2.trans (by norm_num)⟩

include hc hM hm hcount hlo hl hd hd' hp hf hu hJ hsize hfC huC hs in
set_option maxHeartbeats 1400000 in
theorem numerical_data {z : ℝ} (hz : z ∈ Icc lo (1/4:ℝ))
    (hmin : P.intervalScalarRatio lo (1/4) = P.durationScalarRatio z) :
    let e := Validation.error P Ξ F y (NeZero.pos m) (shifted_range hs f)
    let H := (∫ a, empiricalTarget lo (1/4) a ∂P.trainingCoordinateLaw m)-2/m
    CalibrationData P D Z R U (computed lo f) (scoreError P lo z f) (penalty lo f) e
      lo shift (stepError lo/m) m
      (targetSignedErrorMeanConstant lo (1/4)*(1+P.totalFirstMoment*(1+P.totalFirstMoment)))
      (targetSignedErrorSecondMomentConstant lo) H := by
  letI := P.reservoirLaw_probability m
  have hF := Runtime.family_measurable (J:=J) lo d s width p u hu
  have ht := shifted_measurable (J:=J) lo shift f hf
  have hρ : ∀ q, y q ∈ Ioc (0:ℝ) 1 := shifted_range hs f
  have hy : ∀ q, y q ≤ 3/4 := fun q => (Runtime.target_range lo hs f q).2
  have hsize' : (m:ℝ)*(1/4-lo) ≤ J := by
    have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg m) hn)
      (sub_nonneg.mpr hl)).trans hsize
  obtain ⟨htg,hB⟩ := target_on_trial P hc ν Ξ hlo hl hm hcount hJ hsize' f hf hfC hz hmin
  let e := Validation.error P Ξ F y (NeZero.pos m) hρ
  have he := error_measurable P Ξ F y hF ht (NeZero.pos m) hρ
  have hb := error_abs_le_one P (bank ν J) Ξ F y hF (NeZero.pos m) hρ
  have hi : Integrable e D := Integrable.of_bound he.aestronglyMeasurable 1
    (hb.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  have hi2 : Integrable (fun x => e x^2) D := Integrable.of_bound
    (he.pow_const 2).aestronglyMeasurable 1 (hb.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hem := error_moments P (bank ν J) Ξ F y hF ht (NeZero.pos m) hρ
  refine ⟨measurable_coefficient F y hF ht _,fun x => grid_range hl _,
    reward_integrable P (bank ν J) Ξ F y hF ht (P.integrable_maximum_of_bounded hc),
    duration_integrable P (bank ν J) Ξ F y hF ht,?_,htg,fun x => (penalty_bounds lo f x).1,
    hB,hi,hi2,hem.1.trans (one_div_le_one_div_of_le (by positivity) (by linarith)),hem.2,?_⟩
  · intro x
    exact ⟨policyAt Ξ F hF x.1 (selected F y x),rfl,duration_policy_eq P Ξ F hF _ _⟩
  · intro z₀ hz₀
    have hcut := calibratedCountCutoff_ge_four_log (m:=m) (by omega)
    have hpc : P.positiveCount ≤ calibratedCountCutoff m := by
      linarith only [hcount,hcut,show 0 ≤ P.positiveCount from P.tailCount_nonnegative 0]
    have hmap : MeasurePreserving (Prod.fst : Ω → Reservoir n m) D (P.reservoirLaw m) :=
      measurePreserving_fst
    filter_upwards [tags_mem P (bank ν J) Ξ,hmap.quasiMeasurePreserving.ae (reservoir_unit P hc)]
      with w hw hq
    exact numerical_rank_bounds P hc ξ hlo hl hd (by linarith) hp s width u hu y hρ hy w
      (fun i l => (hq i l).1) hpc (huC w.1 hq) hJ hsize hM hw hz₀

end
end ProphetSecretary.FixedHorizon
