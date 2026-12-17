import ProphetSecretary.Statistics.CalibratedInput
import ProphetSecretary.Probability.WeightedClockVariance

/-! # Exact empirical positive-count mean and variance -/

set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m : ℕ} [NeZero m]

lemma empiricalPositiveCount_moments (P : Instance n) :
    MemLp (@empiricalPositiveCount n m) 2 (P.trainingCoordinateLaw m) ∧
    (∫ y,empiricalPositiveCount y ∂P.trainingCoordinateLaw m)=P.positiveCount ∧
    variance (@empiricalPositiveCount n m) (P.trainingCoordinateLaw m)≤P.positiveCount/(m:ℝ) := by
  let μ := P.trainingCoordinateLaw m
  let X : (Fin n × Fin m) → ℝ → ℝ := fun q => centeredIndicator (Ioi 0) ((P.law q.1).real (Ioi 0))
  let Y : ((Fin n × Fin m) → ℝ) → ℝ := fun y => ∑ q,X q (y q)
  have hXm (q : Fin n × Fin m) : Measurable (X q) := centeredIndicator_measurable measurableSet_Ioi _
  have hb (q : Fin n × Fin m) (x : ℝ) : |X q x|≤1 := centeredIndicator_abs_le_one _ measureReal_nonneg measureReal_le_one x
  have hLp (q : Fin n × Fin m) : MemLp (X q) 2 (P.law q.1) := MemLp.of_bound (hXm q).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb q x)
  have hCoord (q : Fin n × Fin m) : Integrable (fun y => X q (y q)) μ :=
    (measurePreserving_eval (fun q : Fin n × Fin m => P.law q.1) q).integrable_comp_of_integrable ((hLp q).integrable (by norm_num))
  have hMean (q : Fin n × Fin m) : (∫ y,X q (y q) ∂μ)=0 := by
    have hp : MeasurePreserving (fun y : (Fin n × Fin m) → ℝ => y q) μ (P.law q.1) := measurePreserving_eval (fun q : Fin n × Fin m => P.law q.1) q
    have h := integral_map (μ:=μ) hp.measurable.aemeasurable (hXm q).aestronglyMeasurable
    rw [hp.map_eq,centeredIndicator_mean measurableSet_Ioi] at h
    exact h.symm
  have hYm : Measurable Y := Finset.measurable_sum _ (fun q _ => (hXm q).comp (measurable_pi_apply q))
  have hYMean : (∫ y,Y y ∂μ)=0 := by
    rw [show Y=(fun y => ∑ q,X q (y q)) from rfl,integral_finsetSum _ (fun q _ => hCoord q)]
    simp only [hMean,Finset.sum_const_zero]
  have hYb (y : (Fin n × Fin m) → ℝ) : |Y y|≤n*m := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun q _ => hb q (y q))).trans_eq (by simp))
  have hYLp : MemLp Y 2 μ := MemLp.of_bound hYm.aestronglyMeasurable (n*m)
    (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hYb y)
  have hVar : variance Y μ≤(m:ℝ)*P.positiveCount := by
    have hsum := variance_sum_pi hLp
    have he : variance Y μ=∑ q : Fin n × Fin m,variance (X q) (P.law q.1) := by
      convert hsum using 1
      congr 1
      funext y
      simp only [Y,Finset.sum_apply]
    rw [he]
    calc
      _ ≤ ∑ q : Fin n × Fin m,(P.law q.1).real (Ioi 0) := by
        apply Finset.sum_le_sum
        intro q _
        rw [variance_eq_integral (hXm q).aemeasurable]
        simp only [X,centeredIndicator_mean measurableSet_Ioi,sub_zero,centeredIndicator_secondMoment measurableSet_Ioi]
        exact sub_le_self _ (sq_nonneg _)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
        rfl
  have hm : (m:ℝ)≠0 := by exact_mod_cast (NeZero.ne m)
  have he (y : (Fin n × Fin m) → ℝ) : empiricalPositiveCount y=(m:ℝ)⁻¹*Y y+P.positiveCount := by
    have hsum : (∑ q : Fin n × Fin m,(P.law q.1).real (Ioi 0))=(m:ℝ)*P.positiveCount := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
      rfl
    simp only [Y,X,centeredIndicator,mem_Ioi,Finset.sum_sub_distrib,hsum,empiricalPositiveCount]
    field_simp
    ring
  have hFun : (@empiricalPositiveCount n m)=(fun y => (m:ℝ)⁻¹*Y y+P.positiveCount) := funext he
  rw [hFun]
  refine ⟨(hYLp.const_mul _).add (memLp_const _),?_,?_⟩
  · rw [integral_add ((hYLp.integrable (by norm_num)).const_mul _) (integrable_const _),integral_const_mul,hYMean]
    simp only [mul_zero,integral_const,probReal_univ,one_smul,zero_add]
  · rw [variance_add_const (hYm.const_mul (m:ℝ)⁻¹).aestronglyMeasurable,variance_const_mul]
    apply (mul_le_mul_of_nonneg_left hVar (sq_nonneg _)).trans_eq
    field_simp

end ProphetSecretary.Statistics.Calibration
