import ProphetSecretary.FixedHorizon.ValidationMesh
import ProphetSecretary.FixedHorizon.ValidationCoupling
import ProphetSecretary.FixedHorizon.HybridTraining
import ProphetSecretary.FixedHorizon.RuntimeFloor

/-! # Validation and online guarantees for the numerical family -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

open ProphetSecretary.FixedHorizon.Runtime

variable [NeZero n] [NeZero m] (P : Instance n) (hcap : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1)
  (ν : Measure S) [IsProbabilityMeasure ν] {lo d mix : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
  (hd : 0 ≤ d) (hd' : d ≤ lo/2) (hp : mix ∈ Icc (0:ℝ) 1)
  (s width : ℝ) (estimate : ContinuationEstimator n m S)
  (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × S))) =>
    estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))

local notation "Ξ" => runLaw (n:=n) (J:=J) ν
local notation "F" => family (J:=J) lo d s width mix estimate

def confidence (ν : Measure S) (lo : ℝ) (estimate : ContinuationEstimator n m S)
    (J : ℕ) (q : Reservoir n m) : Prop :=
  ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
    ν.real {r | discretePolicyAccuracy m (lo/2) < |estimate (calibratedReservoir q) A u z r-
      (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|} ≤
      discretePolicyFailureBound n m J

include hcap hlo hl hd hd' hp he in
theorem numerical_time (q : Reservoir n m) (hq : ∀ i l,0 ≤ q i l)
    (hP : P.positiveCount ≤ calibratedCountCutoff m)
    (hConf : confidence ν lo estimate J q) (j : Fin (J+1)) :
    |duration P Ξ F q j -
      (mixedRule (totalEmpiricalInstance (calibratedReservoir q)) (grid lo J j) d s width mix).meanDuration
        P mixedLaw| ≤ 9/(m:ℝ) := by
  have hz := grid_range hl j
  have hdiff := family_disagreement P ν hlo hl hd hd' s width mix estimate he q hq hP hConf j
  exact (compare P hcap Ξ F (family_measurable _ _ _ _ _ estimate he) q j _
    (totalEmpiricalInstance_integrable (calibratedReservoir q)) hz.2 hd (by linarith only [hz.1,hlo,hd'])
    hp s width coins (coins_preserving ν) (by positivity : (0:ℝ) ≤ 9/m) hdiff).1

include hcap hlo hl hd hd' hp he in
theorem numerical_adjacent (q : Reservoir n m) (hq : ∀ i l,0 ≤ q i l)
    (hP : P.positiveCount ≤ calibratedCountCutoff m)
    (hConf : confidence ν lo estimate J q) (hJ : 0 < J)
    (hSize : (m:ℝ)*n*(1/4-lo) ≤ J) (j : Fin J) :
    duration P Ξ F q j.succ - duration P Ξ F q j.castSucc ≤ (24+6/lo)/(m:ℝ) := by
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  let a := grid lo J j.castSucc
  let b := grid lo J j.succ
  have ha := (grid_range hl j.castSucc).1
  have hab : a ≤ b := grid_mono hl (Fin.castSucc_le_succ j)
  have hstep : b-a ≤ 1/((m:ℝ)*n) := by
    have hmesh := familyCoefficient_mesh (Nat.mul_pos hm hn) hJ
      (zlo:=lo) (zhi:=1/4) (by simpa only [Nat.cast_mul] using hSize) j.isLt
    rw [Nat.cast_mul] at hmesh
    exact hmesh
  have htime := numerical_time P hcap ν hlo hl hd hd' hp s width estimate he q hq hP hConf
  have hadj := mixed_adjacent P _ (totalEmpiricalInstance_integrable (calibratedReservoir q))
    hlo ha hab hd hd' s width mix
  have hmul : 3 * (n:ℝ) * ((b-a)/(lo/2)) ≤ (6/lo)/(m:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstep
      (half_pos hlo).le) (by positivity : 0 ≤ 3 * (n:ℝ))).trans_eq ?_
    field_simp
    all_goals ring
  have hh := hadj.trans hmul
  have h1 := (abs_le.mp (htime j.succ)).2
  have h2 := (abs_le.mp (htime j.castSucc)).1
  rw [add_div]
  have h0 : 18/(m:ℝ) ≤ 24/(m:ℝ) := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg m)
  have h18 : 18/(m:ℝ) = 9/m + 9/m := by ring
  dsimp only [a,b] at hh
  linarith only [hh,h1,h2,h0,h18]

omit [MeasurableSpace T] in
include hcap hlo hl hd hd' hp he in
set_option maxHeartbeats 1000000 in
theorem numerical_rank_bounds (target : Reservoir n m × T → ℝ)
    (hρ : ∀ w, target w ∈ Ioc (0:ℝ) 1) (hy : ∀ w, target w ≤ 3/4)
    (w : Offline n m T (RunSeed n J S)) (hq : ∀ i l,0 ≤ w.1 i l)
    (hP : P.positiveCount ≤ calibratedCountCutoff m)
    (hConf : confidence ν lo estimate J w.1) (hJ : 0 < J)
    (hSize : (m:ℝ)*n*(1/4-lo) ≤ J) (hM : P.expectedMaximum ≤ 1/64)
    (hv : ∀ l,(w.2.2 l).2 ∈ Icc (0:ℝ) 1) {z₀ : ℝ} (hz₀ : z₀ ∈ Icc lo (1/4:ℝ)) :
    let T' := duration P Ξ F w.1 (selected F target w)
    let Z := coefficient F target (grid lo J) w
    let y := target (w.1,w.2.1)
    let e := error P Ξ F target (NeZero.pos m) hρ w
    let δ := (24+6/lo)/(m:ℝ)
    0 ≤ y+e ∧ y+e-δ-8*e^2 ≤ T' ∧ (Z-z₀)*(T'-(y+e)) ≤ δ ∧
      (T' ≤ y+e ∨ Z = lo) := by
  have hlast := family_last_duration P (P.integrable_maximum_of_bounded hcap) hM ν lo hd
    (by linarith only [hd',hl]) s width mix estimate he w.1 hJ
  have hF := family_measurable (J:=J) lo d s width mix estimate he
  have hmono : Ordered F := family_mono hl d s width mix estimate
  have hd0 : 0 ≤ (24+6/lo)/(m:ℝ) := by positivity
  have hz : z₀ ∈ Icc (grid lo J 0) (grid lo J (Fin.last J)) := by
    rw [grid_first,grid_last lo hJ]
    exact hz₀
  have h := rank_bounds P Ξ F target hF hmono (NeZero.pos m) hρ hy (grid lo J) (grid_mono hl)
    hz hd0 w hv (numerical_adjacent P hcap ν hlo hl hd hd' hp s width estimate he w.1 hq hP hConf
      hJ hSize) hlast
  dsimp only at h ⊢
  rw [grid_first,grid_last lo hJ] at h
  refine ⟨?_,h.1,h.2.1.trans (mul_le_of_le_one_left hd0 (by linarith only [hlo])),h.2.2⟩
  have htime (j : Fin (J+1)) : Measurable (fun ω => times F w.1 ω j) :=
    measurable_times F hF measurable_const measurable_id j
  have hi := validationAuxiliaryRank_interval (P.worldLaw Ξ) (times F w.1) htime
    (NeZero.pos m) (target (w.1,w.2.1)) (hρ _) w.2.2 hv
  exact measureReal_nonneg.trans hi.1

omit [MeasurableSpace T] in
include hcap hlo hl hd hd' hp he in
set_option maxHeartbeats 1000000 in
theorem numerical_payoffs (target : Reservoir n m × T → ℝ)
    (w : Offline n m T (RunSeed n J S)) (hq : ∀ i l,0 ≤ w.1 i l)
    (hP : P.positiveCount ≤ calibratedCountCutoff m)
    (hConf : confidence ν lo estimate J w.1) :
    let j := selected F target w
    let Z := coefficient F target (grid lo J)
    let T' := duration P Ξ F w.1 j
    let r := optimalScalarValue P 1 (Z w) - reward P Ξ F w.1 j - Z w*T'
    let loss := 18/(m:ℝ) + 2*(if calibratedCountCutoff m <
      empiricalPositiveCount (reservoirCoordinates w.1) then (1:ℝ) else 0)
    r ≤ frozenMixedRegret P Z d s width mix w + loss ∧
      ∀ i, T' + mix*frozenGain P i Z d s width w - loss ≤ reach P Ξ F w.1 j i := by
  let j := selected F target w
  let Z := coefficient F target (grid lo J)
  have hz : Z w ∈ Icc lo (1/4:ℝ) := grid_range hl j
  let δ := 9/(m:ℝ) + (if calibratedCountCutoff m <
      empiricalPositiveCount (reservoirCoordinates w.1) then (1:ℝ) else 0)
  have hh : (P.worldLaw Ξ).real {ω | ∃ i,
      (F j).action (w.1,ω.2.2) Finset.univ ω.1 ω.2.1 i ≠
      (mixedRule (totalEmpiricalInstance w.1) (Z w) d s width mix).action (coins ω.2.2)
        Finset.univ ω.1 ω.2.1 i} ≤ δ := by
    by_cases h : calibratedCountCutoff m < empiricalPositiveCount (reservoirCoordinates w.1)
    · unfold δ
      rw [if_pos h]
      exact measureReal_le_one.trans (le_add_of_nonneg_left (by positivity))
    · have hx := family_disagreement P ν hlo hl hd hd' s width mix estimate he w.1 hq hP hConf j
      rw [show calibratedReservoir w.1 = w.1 from if_pos (le_of_not_gt h)] at hx
      unfold δ
      rw [if_neg h,add_zero]
      exact hx
  have hδ : 0 ≤ δ := measureReal_nonneg.trans hh
  have hc := compare P hcap Ξ F (family_measurable _ _ _ _ _ estimate he) w.1 j _
    (totalEmpiricalInstance_integrable w.1) hz.2 hd (by linarith only [hz.1,hlo,hd'])
    hp s width coins (coins_preserving ν) hδ hh
  have heq : 18/(m:ℝ) + 2*(if calibratedCountCutoff m <
      empiricalPositiveCount (reservoirCoordinates w.1) then (1:ℝ) else 0) = 2*δ := by
    unfold δ
    ring
  dsimp only
  rw [heq]
  exact hc.2

end

end ProphetSecretary.FixedHorizon.Validation
