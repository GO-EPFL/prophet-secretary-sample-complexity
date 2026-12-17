import ProphetSecretary.Statistics.FixedReferenceRatioMoments
import ProphetSecretary.Statistics.EmpiricalFirstMoment

/-! # Empirical first moment and duration of a fixed policy -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics ProphetSecretary.Statistics.Calibration

variable {n m : ℕ} [NeZero m]

theorem target_first_moment_variance (P : Instance n)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    let μ := P.trainingCoordinateLaw m
    let D := fun a => (trainingInstance a).totalFirstMoment - P.totalFirstMoment
    Integrable (fun a => D a ^ 2) μ ∧ (∫ a, D a ^ 2 ∂μ) ≤ P.totalFirstMoment / m := by
  let μ := P.trainingCoordinateLaw m
  let X := fun (_ : Fin n × Fin m) (x : ℝ) => max 0 x
  let F := fun a : (Fin n × Fin m) → ℝ => ∑ j, X j (a j)
  have hP := P.integrable_maximum_of_bounded hcap
  have hXm (j : Fin n × Fin m) : Measurable (X j) := measurable_const.max measurable_id
  have hXb (j : Fin n × Fin m) : ∀ᵐ x ∂P.law j.1, ‖X j x‖ ≤ 1 := by
    filter_upwards [hcap j.1,P.nonnegative j.1] with x hu hx
    simpa only [X,max_eq_right hx,Real.norm_eq_abs,abs_of_nonneg hx] using hu
  have hLp (j : Fin n × Fin m) : MemLp (X j) 2 (P.law j.1) :=
    MemLp.of_bound (hXm j).aestronglyMeasurable 1 (hXb j)
  have hv (j : Fin n × Fin m) : variance (X j) (P.law j.1) ≤ ∫ x,x ∂P.law j.1 := by
    have hi := (memLp_two_iff_integrable_sq (hXm j).aestronglyMeasurable).mp (hLp j)
    apply (variance_le_expectation_sq (hXm j).aestronglyMeasurable).trans
    apply integral_mono_ae hi (P.integrable_maximum_iff.mp hP j.1)
    filter_upwards [hcap j.1,P.nonnegative j.1] with x h1 h0
    change (max 0 x)^2 ≤ x
    rw [max_eq_right h0]
    nlinarith
  have hvar : variance F μ ≤ (m:ℝ)*P.totalFirstMoment := by
    have hsum := variance_sum_pi (μ := fun j : Fin n × Fin m => P.law j.1) (X := X) hLp
    have he : variance F μ = ∑ j : Fin n × Fin m, variance (X j) (P.law j.1) := by
      convert hsum using 1
      congr 1
      funext a
      simp only [F,Finset.sum_apply]
    rw [he]
    apply (Finset.sum_le_sum (fun j _ => hv j)).trans_eq
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    rfl
  let S := fun a : (Fin n × Fin m) → ℝ => (trainingInstance a).totalFirstMoment
  have heq : S = fun a => (m:ℝ)⁻¹ * F a := by
    funext a
    change (∑ i, ∫ x,x ∂(totalEmpiricalInstance (reservoirCoordinates.symm a)).law i) = _
    simp_rw [empirical_coordinate_firstMoment_eq]
    unfold F
    rw [Fintype.sum_prod_type,Finset.mul_sum]
  have hvar' : variance S μ ≤ P.totalFirstMoment / m := by
    rw [heq,variance_const_mul]
    apply (mul_le_mul_of_nonneg_left hvar (sq_nonneg _)).trans_eq
    have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    field_simp
  have hm : Measurable S := measurable_totalEmpirical_totalFirstMoment
    (fun i j => measurable_pi_apply (i,j))
  have hmean : (∫ a,S a ∂μ) = P.totalFirstMoment := P.integral_empirical_totalFirstMoment hP
  rw [variance_eq_integral hm.aemeasurable,hmean] at hvar'
  refine ⟨?_, hvar'⟩
  apply Integrable.of_bound ((hm.sub_const _).pow_const 2).aestronglyMeasurable
    (((n:ℝ)+P.totalFirstMoment)^2)
  filter_upwards [P.training_array_cap_ae (k := m) hcap] with a ha
  have hQ : ∀ i,∀ᵐ x ∂(trainingInstance a).law i, x ≤ 1 :=
    totalEmpiricalInstance_bounded _ zero_le_one (fun i j => ha (i,j))
  have hsum : S a ≤ (n:ℝ) := by
    change (∑ i, ∫ x,x ∂(trainingInstance a).law i) ≤ _
    have hqi := (trainingInstance a).integrable_maximum_of_bounded hQ
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h := integral_mono_ae ((trainingInstance a).integrable_maximum_iff.mp hqi i)
          (integrable_const (1:ℝ)) (hQ i)
        simpa using h
      _ = _ := by simp
  have h0 : 0 ≤ S a := (trainingInstance a).totalFirstMoment_nonnegative
  change ‖(S a - P.totalFirstMoment)^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [P.totalFirstMoment_nonnegative],by linarith [P.totalFirstMoment_nonnegative]⟩

end ProphetSecretary.FixedHorizon
