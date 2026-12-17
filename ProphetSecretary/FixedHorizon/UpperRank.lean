import ProphetSecretary.FixedHorizon.UpperCalibration
import ProphetSecretary.Statistics.DiscreteReportedDuration

/-!
# Signed rank estimates for the reduced validation target

The target may lie below one half. The final policy only needs mean duration
at least seven eighths. The first and last categories contribute with the
correct sign to the selected coefficient's gap comparison.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {J m : ℕ}

def rankCategory (t : Y → Fin (J+1) → ℝ) (y : ℝ)
    (v : Fin m → (Y × ℝ) × ℝ) : Fin (J+2) :=
  discreteSelectedCategory (fun l => orderedDurationIndex (t (v l).1.1) (v l).1.2) y

lemma rankCategory_measurable (t : Y → Fin (J+1) → ℝ)
    (ht : ∀ j, Measurable (fun w => t w j)) (y : ℝ) :
    Measurable (rankCategory (m := m) t y) := by
  let Ω := Fin m → (Y × ℝ) × ℝ
  let f := fun v : Ω => fun l => orderedDurationIndex (t (v l).1.1) (v l).1.2
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro l
    exact measurable_orderedDurationIndex (Ω := Ω) (J := J)
      (t := fun v => t (v l).1.1) (u := fun v => (v l).1.2)
      (fun j => (ht j).comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply l))))
      (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply l)))
  have hg : Measurable (fun c : Fin m → Fin (J+2) => discreteSelectedCategory c y) :=
    measurable_of_finite _
  exact hg.comp hf

theorem selected_rank_cases (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hMono : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j ∈ Icc (0:ℝ) 1)
    (Z : Fin (J+1) → ℝ) (hZ : Monotone Z)
    {δ : ℝ} (hAdj : ∀ j : Fin J,(∫ y,t y j.succ ∂μ)-(∫ y,t y j.castSucc ∂μ) ≤ δ)
    (hLast : 7/8 ≤ ∫ y,t y (Fin.last J) ∂μ)
    (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1)
    (v : Fin m → (Y × ℝ) × ℝ) (hv : ∀ l,(v l).2 ∈ Icc (0:ℝ) 1) :
    let j := validationPolicyIndex (rankCategory t y v)
    let T := ∫ w, t w j ∂μ
    let x := y + discreteValidationError μ t hm y hy v
    (Z j = Z 0 ∧ x ≤ T) ∨
    (x - δ ≤ T ∧ T ≤ x ∧ Z 0 ≤ Z j ∧ Z j ≤ Z (Fin.last J)) ∨
    (Z j = Z (Fin.last J) ∧ T ≤ x ∧ 7/8 ≤ T) := by
  let c := rankCategory t y v
  let x := y + discreteValidationError μ t hm y hy v
  have hT : x ∈ Icc ((validationCategoryLaw μ t).real (Iio c))
      ((validationCategoryLaw μ t).real (Iic c)) :=
    validationAuxiliaryRank_interval μ t ht hm y hy v hv
  change (Z (validationPolicyIndex c) = _ ∧ _) ∨ _ ∨ _
  by_cases hc : c = 0
  · left
    change _ ∧ x ≤ ∫ w, t w (validationPolicyIndex c) ∂μ
    rw [hc, validationPolicyIndex_zero]
    have hclosed := validationCategoryLaw_closed μ t ht hMono hRange (0 : Fin (J+1))
    exact ⟨rfl,hT.2.trans_eq (by simpa only [hc,Fin.castSucc_zero] using hclosed)⟩
  right
  have hupper : (∫ w,t w (validationPolicyIndex c) ∂μ) ≤ x :=
    (selectedPolicy_reportedMean_eq_left μ t ht hMono hRange c hc).trans_le hT.1
  change (x - δ ≤ (∫ w,t w (validationPolicyIndex c) ∂μ) ∧
      (∫ w,t w (validationPolicyIndex c) ∂μ) ≤ x ∧ Z 0 ≤ Z (validationPolicyIndex c) ∧
      Z (validationPolicyIndex c) ≤ Z (Fin.last J)) ∨
    (Z (validationPolicyIndex c) = Z (Fin.last J) ∧
      (∫ w,t w (validationPolicyIndex c) ∂μ) ≤ x ∧ 7/8 ≤ ∫ w,t w (validationPolicyIndex c) ∂μ)
  by_cases hj : validationPolicyIndex c = Fin.last J
  · exact Or.inr ⟨congrArg Z hj,hupper,by rw [hj]; exact hLast⟩
  left
  refine ⟨?_,hupper,hZ (Fin.zero_le _),hZ (Fin.le_last _)⟩
  obtain ⟨j,hj'⟩ := Fin.exists_succ_eq_of_ne_zero hc
  rw [← hj', validationPolicyIndex_succ] at hj ⊢
  have hjlt : j.val < J := by
    have hne : j.val ≠ J := fun he => hj (Fin.ext he)
    have hle : j.val ≤ J := Nat.le_of_lt_succ j.isLt
    omega
  let i : Fin J := ⟨j.val,hjlt⟩
  have hi : i.castSucc = j := Fin.ext rfl
  have hci : i.succ.castSucc = c := (show i.succ.castSucc = j.succ from Fin.ext rfl).trans hj'
  have hclosed := validationCategoryLaw_closed μ t ht hMono hRange i.succ
  rw [hci] at hclosed
  have hnext := hT.2.trans_eq hclosed
  have hgap := hAdj i
  rw [hi] at hgap
  linarith only [hnext,hgap]

theorem rank_signed_bounds (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hMono : ∀ y,Monotone (t y)) (hRange : ∀ y j,t y j ∈ Icc (0:ℝ) 1)
    (Z : Fin (J+1) → ℝ) (hZ : Monotone Z)
    {z₀ δ : ℝ} (hz₀ : z₀ ∈ Icc (Z 0) (Z (Fin.last J))) (hδ : 0 ≤ δ)
    (hAdj : ∀ j : Fin J,(∫ y,t y j.succ ∂μ)-(∫ y,t y j.castSucc ∂μ) ≤ δ)
    (hLast : 7/8 ≤ ∫ y,t y (Fin.last J) ∂μ)
    (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) (hy' : y ≤ 3/4)
    (v : Fin m → (Y × ℝ) × ℝ) (hv : ∀ l,(v l).2 ∈ Icc (0:ℝ) 1) :
    let j := validationPolicyIndex (rankCategory t y v)
    let T := ∫ w, t w j ∂μ
    let e := discreteValidationError μ t hm y hy v
    y + e - δ - 8 * e ^ 2 ≤ T ∧
      (Z j - z₀) * (T-(y+e)) ≤ (Z (Fin.last J) - Z 0)*δ := by
  have hc := selected_rank_cases μ t ht hMono hRange Z hZ hAdj hLast hm hy v hv
  have h := rank_duration_estimates hz₀.1 hz₀.2 hδ hy' hc
  simpa only [add_sub_cancel_left] using h

end

end ProphetSecretary.FixedHorizon
