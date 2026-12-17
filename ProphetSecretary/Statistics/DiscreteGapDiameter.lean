import ProphetSecretary.Model.FiniteScalarDiameter
import ProphetSecretary.Model.RankFirstMoment
import ProphetSecretary.Statistics.CalibrationCovariance

/-!
# Uniform coefficient control for discrete calibration

The reference coefficient minimizes the true scalar gap on the fixed
coefficient interval. It is distinct from the ratio minimizer used in
the signed target error. Bounded first moment gives quadratic diameter;
otherwise the rank-based gap floor supplies a coarser diameter bound.
-/

open MeasureTheory Set
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model

lemma normalizedCoefficient_interval {lo z : ℝ} (hlo : 0<lo) (hz : z∈Icc lo (1/4:ℝ)) :
    normalizedCoefficient z∈Icc (4/5:ℝ) (1/(1+lo)) := by
  have hz0 := hlo.trans_le hz.1
  constructor
  · unfold normalizedCoefficient
    apply (le_div_iff₀ (by linarith only [hz0] : 0<1+z)).mpr
    linarith only [hz.2]
  · exact one_div_le_one_div_of_le (by linarith only [hlo] : 0<1+lo) (by linarith only [hz.1])

/-- All structural constants precede the instance and its finite size. -/
theorem discrete_gap_diameter_constants (μ lo : ℝ) (hμ : 0<μ) (hlo : 0<lo) (hloHi : lo<1/4) :
    ∃ S₀ K η : ℝ,0≤S₀ ∧ 0<K ∧ 0<η ∧
      ∀ (n : ℕ) (P : Instance n),
        (∀ i,∀ᵐ x ∂P.law i,x≤1) → μ≤P.expectedMaximum →
        ∃ z₀∈Icc lo (1/4:ℝ),
          (∀ z∈Icc lo (1/4:ℝ),(z-z₀)^2≤K*(if P.totalFirstMoment≤S₀ then 1 else 1+P.positiveCount)*
            normalizedScalarGap P (normalizedCoefficient z)) ∧
          (S₀<P.totalFirstMoment → ∀ z∈Icc lo (1/4:ℝ),
            η/(1+P.positiveCount)<normalizedScalarGap P (normalizedCoefficient z)) := by
  let b := 1/(1+lo)
  have hb : b∈Ioo (4/5:ℝ) 1 := by
    constructor
    · apply (lt_div_iff₀ (by linarith only [hlo] : 0<1+lo)).mpr
      linarith only [hloHi]
    · exact (div_lt_one (by linarith only [hlo] : 0<1+lo)).mpr (by linarith only [hlo])
  let δ := min (1/5:ℝ) (1-b)
  have hδ : 0<δ := lt_min (by norm_num) (by linarith only [hb.2])
  have hδ2 : δ≤1/2 := (min_le_left _ _).trans (by norm_num)
  have hInterior {w : ℝ} (hw : w∈Icc (4/5:ℝ) b) : w∈Icc δ (1-δ) := by
    have hd1 : δ≤1/5 := min_le_left _ _
    have hd2 : δ≤1-b := min_le_right _ _
    constructor <;> linarith only [hw.1,hw.2,hd1,hd2]
  let S₀ := max (rankFirstMomentUniformBound δ) 0
  let η := rankFirstMomentGapRadius δ
  have hS₀ : 0≤S₀ := le_max_right _ _
  have hη : 0<η := rankFirstMomentGapRadius_pos hδ
  obtain ⟨D,hD,hDiameter⟩ := finite_quadratic_scalar_diameter 1 S₀ μ δ (by norm_num) hS₀ hμ hδ
  let K := max (8*D) (1/η)
  have hK : 0<K := (by positivity : 0<8*D).trans_le (le_max_left _ _)
  refine ⟨S₀,K,η,hS₀,hK,hη,?_⟩
  intro n P hcap hMean
  have hP := P.integrable_maximum_of_bounded hcap
  obtain ⟨l₀,hl₀,hMin⟩ := normalizedScalarGap_exists_minimizer_on P hP
    (by norm_num : (0:ℝ)≤4/5) hb.1.le hb.2.le
  let z₀ := (1-l₀)/l₀
  have hlp : 0<l₀ := (by norm_num : (0:ℝ)<4/5).trans_le hl₀.1
  have hz₀ : z₀∈Icc lo (1/4:ℝ) := by
    constructor
    · apply (le_div_iff₀ hlp).mpr
      have h := (le_div_iff₀ (by linarith only [hlo] : 0<1+lo)).mp hl₀.2
      nlinarith only [h]
    · exact (div_le_iff₀ hlp).mpr (by linarith only [hl₀.1])
  have hNorm : normalizedCoefficient z₀=l₀ := by unfold normalizedCoefficient; dsimp [z₀]; field_simp; ring
  have hFloor (hLarge : S₀<P.totalFirstMoment) (z : ℝ) (hz : z∈Icc lo (1/4:ℝ)) :
      η/(1+P.positiveCount)<normalizedScalarGap P (normalizedCoefficient z) := by
    by_contra h
    have hw := hInterior (normalizedCoefficient_interval hlo hz)
    have hS := P.totalFirstMoment_le_rank_smallGap (w:=normalizedCoefficient z) (c:=1-normalizedCoefficient z) hcap hδ hδ2 hw.1
      (by linarith only [hw.2]) (by ring) (le_of_not_gt h)
    exact (not_le_of_gt hLarge) (hS.trans (le_max_left _ _))
  refine ⟨z₀,hz₀,?_,hFloor⟩
  intro z hz
  have hw := normalizedCoefficient_interval hlo hz
  have hF : 0≤normalizedScalarGap P (normalizedCoefficient z) := normalizedScalarGap_nonnegative P hP
    ⟨(by norm_num : (0:ℝ)≤4/5).trans hw.1,hw.2.trans hb.2.le⟩
  by_cases hLow : P.totalFirstMoment≤S₀
  · rw [if_pos hLow,mul_one]
    have hC := coefficient_distance_sq ⟨hlo.le.trans hz.1,hz.2⟩ ⟨hlo.le.trans hz₀.1,hz₀.2⟩
    rw [hNorm] at hC
    have hDiam := hDiameter n P hcap hLow hMean _ (hInterior hw) _ (hInterior hl₀)
    have hMin' := hMin (normalizedCoefficient z) hw
    have hScale := mul_le_mul_of_nonneg_left hMin' hD.le
    have hBound : (z-z₀)^2≤8*D*normalizedScalarGap P (normalizedCoefficient z) := by nlinarith only [hC,hDiam,hScale]
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hF)
  · rw [if_neg hLow]
    have hL := P.tailCount_nonnegative 0
    change 0≤P.positiveCount at hL
    have hd : 0<1+P.positiveCount := by linarith only [hL]
    have hFloor' := hFloor (lt_of_not_ge hLow) z hz
    have hScaled := (div_lt_iff₀ hd).mp hFloor'
    have hOne : 1≤(1/η)*(1+P.positiveCount)*normalizedScalarGap P (normalizedCoefficient z) := by
      have h : (1:ℝ)≤(normalizedScalarGap P (normalizedCoefficient z)*(1+P.positiveCount))/η :=
        (le_div_iff₀ hη).mpr (by simpa only [one_mul] using hScaled.le)
      exact h.trans_eq (by ring)
    have hWidth : (z-z₀)^2≤1 := by nlinarith [hz.1,hz.2,hz₀.1,hz₀.2,hlo]
    have hScale := mul_le_mul_of_nonneg_right (le_max_right (8*D) (1/η)) (mul_nonneg (by linarith only [hL] : 0≤1+P.positiveCount) hF)
    exact hWidth.trans (hOne.trans (by convert hScale using 1 <;> ring))

end ProphetSecretary.Statistics.Calibration
