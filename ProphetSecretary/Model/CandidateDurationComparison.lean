import ProphetSecretary.Model.CandidateSelectionVariation
import ProphetSecretary.Model.DisplayedCandidateDelay

/-!
# Integrating the duration floor on candidate disagreement

The deterministic candidate clock is fixed throughout the fresh-future
comparison. The observable disagreement weight is preserved by the actual
law-preserving refresh.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

/-- A conditional fresh-future floor yields the fixed-clock weighted comparison. -/
theorem Policy.candidateDurationComparison_of_delay (π : Policy Unit n) (hπ : π.IsMeasurable)
    (P : Instance n) (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y)
    (hyB : ∀ a,y a∈Icc (0:ℝ) 1) {t κ : ℝ} (ht0 : 0≤t) (ht1 : t<1)
    (hDelay : ∀ᵐ z : World n Unit×ℝ ∂(P.worldLaw (Measure.dirac ())).prod (P.law i),
      π.candidateSelectionIndicator i t z.1≠π.candidateValueSelectionIndicator i t z →
      κ≤∫ ξ,π.candidateDurationDifference i t (refreshCandidateValuePair i t (z,ξ)) ∂P.offerPairsLaw) :
    κ*(∫ z,π.candidateDisagreementWeight i y t z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))≤
      ∫ z : World n Unit×ℝ,|y (z.1.1 i)-y z.2| * π.candidateDurationDifference i t z
        ∂(P.worldLaw (Measure.dirac ())).prod (P.law i) := by
  let μ := (P.worldLaw (Measure.dirac ())).prod (P.law i)
  let ν := P.offerPairsLaw
  let G := π.candidateDisagreementWeight i y t
  let F := π.candidateDurationDifference i t
  have hGM : Measurable G := π.candidateDisagreementWeight_measurable hπ i y hy t
  have hFM : Measurable F := π.candidateDurationDifference_measurable hπ i t
  have hGB : ∀ z,G z∈Icc (0:ℝ) 1 := π.candidateDisagreementWeight_bounds i y hyB t
  have hFB : ∀ᵐ z ∂μ,F z∈Icc (0:ℝ) 1 := π.candidateDurationDifference_bounds_ae P i ht0
  have hGI : Integrable G μ := Integrable.of_bound hGM.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hGB z).1]; exact (hGB z).2)
  have hGFI : Integrable (fun z => G z*F z) μ := by
    apply Integrable.of_bound (hGM.mul hFM).aestronglyMeasurable 1
    filter_upwards [hFB] with z hz
    change ‖G z*F z‖≤1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hGB z).1,abs_of_nonneg hz.1]
    exact mul_le_one₀ (hGB z).2 hz.1 hz.2
  have hMP := P.refreshCandidateValuePair_measurePreserving (Measure.dirac ()) i ht0 ht1
  have hInv := π.candidateDisagreementWeight_refresh_ae P i y ht1
  have hEq := weighted_refresh_integral μ ν (refreshCandidateValuePair i t) hMP G F hGM hFM hGFI hInv
  have hJ : Integrable (fun z : (World n Unit×ℝ)×(Fin n → ℝ×ℝ) =>
      G z.1*F (refreshCandidateValuePair i t z)) (μ.prod ν) := by
    apply (hMP.integrable_comp_of_integrable hGFI).congr
    exact hInv.mono fun z hz => by
      change G (refreshCandidateValuePair i t z)=G z.1 at hz
      change G (refreshCandidateValuePair i t z)*F _=G z.1*F _
      rw [hz]
  have hInnerI : Integrable (fun z => G z*(∫ ξ,F (refreshCandidateValuePair i t (z,ξ)) ∂ν)) μ := by
    simpa only [integral_const_mul] using hJ.integral_prod_left
  have hLow := integral_mono_ae (hGI.const_mul κ) hInnerI
    (show ∀ᵐ z ∂μ,κ*G z≤G z*(∫ ξ,F (refreshCandidateValuePair i t (z,ξ)) ∂ν) by
      filter_upwards [hDelay] with z hz
      by_cases he : π.candidateSelectionIndicator i t z.1=π.candidateValueSelectionIndicator i t z
      · have hG0 : G z=0 := by dsimp only [G,Policy.candidateDisagreementWeight]; rw [he,sub_self,abs_zero,mul_zero]
        rw [hG0,mul_zero,zero_mul]
      · simpa only [mul_comm κ] using mul_le_mul_of_nonneg_left (hz he) (hGB z).1)
  rw [integral_const_mul,← hEq] at hLow
  have hY : Measurable (fun z : World n Unit×ℝ => |y (z.1.1 i)-y z.2|) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Function.comp_def] using
      ((hy.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).sub (hy.comp measurable_snd)).norm
  have hHFI : Integrable (fun z : World n Unit×ℝ => |y (z.1.1 i)-y z.2| * F z) μ := by
    apply Integrable.of_bound (hY.mul hFM).aestronglyMeasurable 1
    filter_upwards [hFB] with z hz
    change ‖|y (z.1.1 i)-y z.2| * F z‖≤1
    rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg hz.1]
    exact mul_le_one₀ (candidateScoreVariation_bound y hyB _ _) hz.1 hz.2
  have hHigh := integral_mono_ae hGFI hHFI (hFB.mono fun z hz => by
    apply mul_le_mul_of_nonneg_right _ hz.1
    change |y (z.1.1 i)-y z.2| * |π.candidateSelectionIndicator i t z.1-
      π.candidateValueSelectionIndicator i t z|≤|y (z.1.1 i)-y z.2|
    exact mul_le_of_le_one_right (abs_nonneg _) (π.candidateSelectionVariation_bound i t z))
  exact hLow.trans hHigh

end ProphetSecretary.Model
