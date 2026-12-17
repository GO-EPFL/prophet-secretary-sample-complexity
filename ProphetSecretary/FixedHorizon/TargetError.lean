import ProphetSecretary.FixedHorizon.TargetValue
import ProphetSecretary.FixedHorizon.TargetDuration
import ProphetSecretary.FixedHorizon.TargetVariance

/-! # One-sided localization without choosing a measurable minimizer -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

variable {n m : ℕ} [NeZero m]

noncomputable def targetCentered (P : Instance n) (π : RandomizedPolicy n) (z Γ : ℝ)
    (a : Fin n × Fin m → ℝ) : ℝ :=
  (π.scalarObjective (trainingInstance a) 1 z - Γ * (trainingInstance a).expectedMaximum)
    - (π.scalarObjective P 1 z - Γ * P.expectedMaximum)

lemma targetCentered_mean (P : Instance n) (π : RandomizedPolicy n) (z Γ : ℝ)
    (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1) :
    Integrable (targetCentered P π z Γ) (P.trainingCoordinateLaw m) ∧
      (∫ a, targetCentered P π z Γ a ∂P.trainingCoordinateLaw m) = 0 := by
  let μ := P.trainingCoordinateLaw m
  let X := fun a : Fin n × Fin m → ℝ => π.scalarObjective (trainingInstance a) 1 z
  let M := fun a : Fin n × Fin m → ℝ => (trainingInstance a).expectedMaximum
  have hX : Integrable X μ := (P.reservoirCoordinates_symm_measurePreserving m).integrable_comp_of_integrable
    (π.integrable_empiricalScalarObjective (k:=m) P hc z)
  have hM : Integrable M μ := (P.memLp_empiricalExpectedMaximum (k:=m) 1 hc 1).integrable (by norm_num)
  have hmeanX : (∫ a, X a ∂μ) = π.scalarObjective P 1 z := by
    have h := (P.reservoirCoordinates_symm_measurePreserving m).integral_comp'
      (fun y : Reservoir n m => π.scalarObjective (totalEmpiricalInstance y) 1 z)
    exact h.trans (π.integral_empiricalScalarObjective P hc z)
  have hmeanM : (∫ a, M a ∂μ) = P.expectedMaximum := P.integral_empiricalExpectedMaximum 1 hc
  have hY : Integrable (fun a => X a - Γ * M a) μ := hX.sub (hM.const_mul Γ)
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  refine ⟨hY.sub (integrable_const _),?_⟩
  change (∫ a, X a - Γ * M a - (π.scalarObjective P 1 z - Γ * P.expectedMaximum) ∂μ) = 0
  rw [integral_sub hY (integrable_const _), integral_sub hX (hM.const_mul _),
    integral_const_mul,hmeanX,hmeanM,integral_const,probReal_univ,one_smul,sub_self]

lemma population_gap_eq (P : Instance n) {lo hi z : ℝ} (hlo : 0 < lo)
    (hz : z ∈ Icc lo hi) (hmin : P.intervalScalarRatio lo hi = P.durationScalarRatio z) :
    scalarGap P 1 z = (P.intervalScalarRatio lo hi - optimalCompetitiveRatio) *
      (P.expectedMaximum+z) := by
  have he := (eq_div_iff (add_pos_of_nonneg_of_pos P.expectedMaximum_nonnegative
    (hlo.trans_le hz.1)).ne').mp hmin
  change P.intervalScalarRatio lo hi * (P.expectedMaximum+z) = optimalScalarValue P 1 z at he
  unfold scalarGap
  rw [one_mul,← he]
  ring

lemma fixedGap_mean (P : Instance n)
    (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1) {lo hi z : ℝ} (hlo : 0 < lo) (hhi : hi ≤ 1/2)
    (hz : z ∈ Icc lo hi) (hmin : P.intervalScalarRatio lo hi = P.durationScalarRatio z) :
    let G := fun a => scalarGap (trainingInstance a) 1 z
    Integrable G (P.trainingCoordinateLaw m) ∧
      (∫ a, G a ∂P.trainingCoordinateLaw m) ≤
        2 * (P.intervalScalarRatio lo hi - optimalCompetitiveRatio) +
          empiricalCandidateRegretConstant lo hi * P.totalFirstMoment * (1+P.totalFirstMoment) / m := by
  let μ := P.trainingCoordinateLaw m
  let M := fun a : Fin n × Fin m → ℝ => (trainingInstance a).expectedMaximum
  let V := fun a : Fin n × Fin m → ℝ => optimalScalarValue (trainingInstance a) 1 z
  have hM : Integrable M μ := (P.memLp_empiricalExpectedMaximum (k:=m) 1 hc 1).integrable (by norm_num)
  have hV : Integrable V μ := integrable_empiricalScalarValue_unit _ hc (hlo.le.trans hz.1)
  have hmeanM : (∫ a, M a ∂μ) = P.expectedMaximum := P.integral_empiricalExpectedMaximum 1 hc
  have hmeanV : (∫ a, V a ∂μ) - optimalScalarValue P 1 z ≤
      empiricalCandidateRegretConstant lo hi * P.totalFirstMoment * (1+P.totalFirstMoment) / m :=
    (empiricalScalarValue_expected_optimism_bound P hc hlo (hz.1.trans hz.2) hz).2
  have hR : Integrable (fun a => optimalCompetitiveRatio * (M a + z)) μ :=
    (hM.add (integrable_const z)).const_mul _
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  dsimp only
  unfold scalarGap
  simp only [one_mul]
  refine ⟨hV.sub hR,?_⟩
  change (∫ a, V a - optimalCompetitiveRatio*(M a + z) ∂μ) ≤ _
  rw [integral_sub hV hR, integral_const_mul,integral_add hM (integrable_const _),
    integral_const,probReal_univ,one_smul,hmeanM]
  have he := population_gap_eq P hlo hz hmin
  unfold scalarGap at he
  rw [one_mul] at he
  have hmax := P.expectedMaximum_le_of_bounded zero_le_one hc
  have hslack := (P.intervalScalarRatio_bounds (P.integrable_maximum_of_bounded hc) hlo
    (hz.1.trans hz.2)).1
  have hscale := mul_le_mul_of_nonneg_left (show P.expectedMaximum + z ≤ 2 by
    linarith only [hmax,hz.2,hhi]) (sub_nonneg.mpr hslack)
  linarith only [hmeanV,he,hscale]

/-- A deviation from the good empirical class costs two squared errors.
The right hand side is measurable without a choice of empirical minimizer. -/
theorem target_distance {lo hi S μ K : ℝ}
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hμ : 0 < μ) (hK : 0 ≤ K)
    (hdiam : ∀ (n : ℕ) (Q : Instance n),
      (∀ i,∀ᵐ x ∂Q.law i,x ≤ 1) → Q.totalFirstMoment ≤ S+1 → μ/2 ≤ Q.expectedMaximum →
      ∀ z ∈ Icc lo (1/2:ℝ), ∀ x ∈ Icc lo (1/2:ℝ),
      (x-z)^2 ≤ K * (scalarGap Q 1 z + scalarGap Q 1 x))
    (P Q : Instance n) (hcapQ : ∀ i,∀ᵐ x ∂Q.law i,x ≤ 1)
    (hSum : P.totalFirstMoment ≤ S) (hMax : μ ≤ P.expectedMaximum)
    {x z : ℝ} (hz : z ∈ Icc lo hi) (hx : x ∈ Icc lo hi) :
    (x-z)^2 ≤ K*(scalarGap Q 1 z + scalarGap Q 1 x) +
      (Q.totalFirstMoment-P.totalFirstMoment)^2 + (4/μ^2)*(Q.expectedMaximum-P.expectedMaximum)^2 := by
  have hQ := Q.integrable_maximum_of_bounded hcapQ
  have hg := mul_nonneg hK (add_nonneg (scalarGap_nonnegative Q hQ zero_le_one
    (hlo.le.trans hz.1)) (scalarGap_nonnegative Q hQ zero_le_one (hlo.le.trans hx.1)))
  have hδ : (x-z)^2 ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mpr
    exact abs_le.mpr ⟨by linarith [hx.1,hz.2], by linarith [hx.2,hz.1]⟩
  by_cases hS : Q.totalFirstMoment ≤ S+1
  · by_cases hM : μ/2 ≤ Q.expectedMaximum
    · exact (hdiam n Q hcapQ hS hM _ ⟨hz.1,hz.2.trans hhi⟩ _ ⟨hx.1,hx.2.trans hhi⟩).trans
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
    · have hb : 1 ≤ 4/μ^2*(Q.expectedMaximum-P.expectedMaximum)^2 := by
        field_simp
        nlinarith only [pow_le_pow_left₀ (show 0 ≤ μ/2 by positivity)
          (show μ/2 ≤ P.expectedMaximum-Q.expectedMaximum by linarith only [hMax,hM]) 2]
      linarith only [hg,hb,hδ,sq_nonneg (Q.totalFirstMoment-P.totalFirstMoment)]
  · have hb := one_le_pow₀ (show 1 ≤ Q.totalFirstMoment-P.totalFirstMoment by linarith only [hS,hSum])
      (n:=2)
    have hn : 0 ≤ 4/μ^2*(Q.expectedMaximum-P.expectedMaximum)^2 := by positivity
    linarith only [hg,hb,hδ,hn]

end ProphetSecretary.FixedHorizon
