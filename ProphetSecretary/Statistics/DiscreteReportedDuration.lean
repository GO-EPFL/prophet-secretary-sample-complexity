import ProphetSecretary.Statistics.DiscreteValidationMoments
import ProphetSecretary.Statistics.DiscreteCalibrationMaster
import ProphetSecretary.Probability.CenteredRangeScore

/-!
# Reported duration at the selected categorical rank

The reported policy uses the left endpoint of the selected population-CDF
interval. Interior jumps cost one adjacent mean increment; the terminal
sentinel is controlled by the quadratic shortfall inequality.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {Y : Type*} [MeasurableSpace Y] {J : ℕ}

/-- Population-CDF interval accounting for the policy actually selected. -/
theorem reportedDuration_categorical_bounds (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hMono : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1)
    {a ρ T : ℝ} (ha : 0≤a) (hρ : ρ≤3/4)
    (hAdj : ∀ j : Fin J,(∫ y,t y j.succ ∂μ)-(∫ y,t y j.castSucc ∂μ)≤a)
    (hLast : 15/16≤∫ y,t y (Fin.last J) ∂μ)
    (c : Fin (J+2))
    (hT : T∈Icc ((validationCategoryLaw μ t).real (Iio c))
      ((validationCategoryLaw μ t).real (Iic c))) :
    (∫ y,t y (validationPolicyIndex c) ∂μ)≤T+(if c=0 then 1 else 0) ∧
    T-a-2*(T-ρ)^2≤∫ y,t y (validationPolicyIndex c) ∂μ := by
  letI := validationCategoryLaw_probability μ t ht
  have hT0 : 0≤T := measureReal_nonneg.trans hT.1
  have hT1 : T≤1 := hT.2.trans measureReal_le_one
  have hMean (j : Fin (J+1)) : (∫ y,t y j ∂μ)∈Icc (0:ℝ) 1 :=
    ProphetSecretary.Probability.integral_mem_range μ (ht j) (fun y => hRange y j)
  by_cases hc0 : c=0
  · subst c
    simp only [validationPolicyIndex_zero,ite_true]
    have hClosed := validationCategoryLaw_closed μ t ht hMono hRange (0:Fin (J+1))
    have hCT : T≤∫ y,t y (0:Fin (J+1)) ∂μ := by
      simpa only [Fin.castSucc_zero] using hT.2.trans_eq hClosed
    exact ⟨by linarith only [(hMean 0).2,hT0],by linarith only [hCT,ha,sq_nonneg (T-ρ)]⟩
  · have hUpper : (∫ y,t y (validationPolicyIndex c) ∂μ)≤T := by
      rw [selectedPolicy_reportedMean_eq_left μ t ht hMono hRange c hc0]
      exact hT.1
    refine ⟨by simpa only [if_neg hc0,add_zero] using hUpper,?_⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hc0
    rw [validationPolicyIndex_succ]
    by_cases hj : j=Fin.last J
    · subst j
      have hShort := discreteCalibration_terminal_shortfall hρ hLast hT1
      linarith only [hShort,ha]
    · have hjlt : j.val<J := by
        have hne : j.val≠J := by intro he; exact hj (Fin.ext he)
        have hle : j.val≤J := Nat.le_of_lt_succ j.isLt
        omega
      let k : Fin J := ⟨j.val,hjlt⟩
      have hk : k.castSucc=j := Fin.ext rfl
      have hc : k.succ.castSucc=j.succ := Fin.ext rfl
      have hClosed := validationCategoryLaw_closed μ t ht hMono hRange k.succ
      rw [hc] at hClosed
      have hNext : T≤∫ y,t y k.succ ∂μ := hT.2.trans_eq hClosed
      have hGap := hAdj k
      rw [hk] at hGap
      linarith only [hNext,hGap,sq_nonneg (T-ρ)]

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Probability
variable {Y : Type*} [MeasurableSpace Y] {J m : ℕ}

/-- The analytical auxiliary rank lies in the selected category's CDF interval. -/
theorem validationAuxiliaryRank_interval (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hm : 0<m) (ρ : ℝ) (hρ : ρ∈Ioc (0:ℝ) 1)
    (z : Fin m → (Y×ℝ)×ℝ) (hz : ∀ l,(z l).2∈Icc (0:ℝ) 1) :
    let c := discreteSelectedCategory (fun l => orderedDurationIndex (t (z l).1.1) (z l).1.2) ρ
    ρ+discreteValidationError μ t hm ρ hρ z∈Icc ((validationCategoryLaw μ t).real (Iio c))
      ((validationCategoryLaw μ t).real (Iic c)) := by
  haveI := validationCategoryLaw_probability μ t ht
  let C : Fin m → Fin (J+2)×ℝ := fun l => (orderedDurationIndex (t (z l).1.1) (z l).1.2,(z l).2)
  have hRaw := discreteValidation_auxiliary_interval (validationCategoryLaw μ t) hm hρ C hz
  convert hRaw using 1
  dsimp only [discreteValidationError,uniformQuantile,validationAuxiliaryPoint,C]
  ring

/-- The reported left endpoint is at most the auxiliary rank, except that
category zero uses the first policy. -/
theorem reportedDuration_categorical_upper (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hMono : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1)
    {T : ℝ} (c : Fin (J+2)) (hT : (validationCategoryLaw μ t).real (Iio c)≤T) :
    (∫ y,t y (validationPolicyIndex c) ∂μ)≤T+(if c=0 then 1 else 0) := by
  by_cases hc : c=0
  · subst c
    simp only [validationPolicyIndex_zero,ite_true]
    have hT0 : 0≤T := measureReal_nonneg.trans hT
    have hMean := integral_mem_range μ (ht 0) (fun y => hRange y 0)
    linarith only [hT0,hMean.2]
  · rw [if_neg hc,add_zero,selectedPolicy_reportedMean_eq_left μ t ht hMono hRange c hc]
    exact hT

/-- The upper reported-mean bound needs no numerical confidence event. -/
theorem discreteReportedDuration_auxiliary_upper (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hMono : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1)
    (hm : 0<m) (ρ : ℝ) (hρ : ρ∈Ioc (0:ℝ) 1)
    (z : Fin m → (Y×ℝ)×ℝ) (hz : ∀ l,(z l).2∈Icc (0:ℝ) 1) :
    let c := discreteSelectedCategory (fun l => orderedDurationIndex (t (z l).1.1) (z l).1.2) ρ
    (∫ y,t y (validationPolicyIndex c) ∂μ)≤ρ+discreteValidationError μ t hm ρ hρ z+(if c=0 then 1 else 0) := by
  exact reportedDuration_categorical_upper μ t ht hMono hRange _
    (validationAuxiliaryRank_interval μ t ht hm ρ hρ z hz).1

/-- Auxiliary tags locate the selected rank inside its population-CDF jump,
so the reported mean satisfies the pathwise calibration bounds. -/
theorem discreteReportedDuration_auxiliary_bounds (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hMono : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j∈Icc (0:ℝ) 1)
    (hm : 0<m) {a ρ : ℝ} (ha : 0≤a) (hρ : ρ∈Icc (1/2:ℝ) (3/4))
    (hAdj : ∀ j : Fin J,(∫ y,t y j.succ ∂μ)-(∫ y,t y j.castSucc ∂μ)≤a)
    (hLast : 15/16≤∫ y,t y (Fin.last J) ∂μ)
    (z : Fin m → (Y×ℝ)×ℝ) (hz : ∀ l,(z l).2∈Icc (0:ℝ) 1) :
    let hρ' : ρ∈Ioc (0:ℝ) 1 := ⟨by linarith only [hρ.1],hρ.2.trans (by norm_num)⟩
    let c := discreteSelectedCategory (fun l => orderedDurationIndex (t (z l).1.1) (z l).1.2) ρ
    let g := discreteValidationError μ t hm ρ hρ' z
    (∫ y,t y (validationPolicyIndex c) ∂μ)≤(ρ+g)+(if c=0 then 1 else 0) ∧
      (ρ+g)-a-2*g^2≤∫ y,t y (validationPolicyIndex c) ∂μ := by
  let hρ' : ρ∈Ioc (0:ℝ) 1 := ⟨by linarith only [hρ.1],hρ.2.trans (by norm_num)⟩
  let c := discreteSelectedCategory (fun l => orderedDurationIndex (t (z l).1.1) (z l).1.2) ρ
  let g := discreteValidationError μ t hm ρ hρ' z
  have hInt : ρ+g∈Icc ((validationCategoryLaw μ t).real (Iio c))
      ((validationCategoryLaw μ t).real (Iic c)) := validationAuxiliaryRank_interval μ t ht hm ρ hρ' z hz
  have h := reportedDuration_categorical_bounds μ t ht hMono hRange ha hρ.2 hAdj hLast c hInt
  have he : (ρ+g)-ρ=g := by ring
  rw [he] at h
  exact h

end ProphetSecretary.Statistics.Calibration
