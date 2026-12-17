import ProphetSecretary.FixedHorizon.UpperMass
import ProphetSecretary.FixedHorizon.DurationFloor

/-!
# Uniform vanishing of the initial upper segment

The coefficient drop is chosen after the desired mass bound and before the
base instance. Its quadratic cost is paid for by a smaller linear shift of
eligible values. A second, independent coefficient step bounds the duration
of the shifted optimizer.
-/

open MeasureTheory Set
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

lemma lowerCoefficient_gap (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z δ : ℝ} (hz : 0 < z) (hδ : 0 ≤ δ) (hsmall : δ ≤ z/2) :
    scalarGap P 1 (z-δ) ≤ 2 * scalarGap P 1 z + 2*δ^2/z := by
  have h := P.durationCoefficient_secondDifference_le hP zero_lt_one hz hδ hsmall
  have hpos := scalarGap_nonnegative P hP zero_le_one (add_nonneg hz.le hδ)
  unfold scalarGap at hpos ⊢
  linarith only [h,hpos]

theorem initial_mass_small {a S r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hS : 0 ≤ S)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrB : 2*r*(S/(a/2)+2) ≤ 16) :
    ∃ h G : ℝ, 0 < h ∧ 0 < G ∧ ∀ (n : ℕ) (P : Instance n),
      Integrable Instance.maximum P.valuesLaw → P.totalFirstMoment ≤ S →
      ∀ z ∈ Icc a 1, scalarGap P 1 z ≤ G → totalMass P (upperCut P z h) ≤ 2*r := by
  let c := a / (4 * (2*S+1))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := by
    unfold c
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hcc : c * (4*(2*S+1)) = a := div_mul_cancel₀ _ (by positivity)
  let t := min (a/4) (a*r^2/1024)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ a/4 := min_le_left _ _
  have ht2 : t ≤ a*r^2/1024 := min_le_right _ _
  let D := 2+2/a
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (show 0 < min (a/2) (min (c*r^3/(128*D)) (t*r^2/512)) by positivity)
  obtain ⟨hδ1,hδ2⟩ := lt_min_iff.mp hδ'
  obtain ⟨hδ3,hδ4⟩ := lt_min_iff.mp hδ2
  let h := c*δ
  have hh : 0 < h := mul_pos hc hδ
  have hsmall : h ≤ δ := mul_le_of_le_one_left hδ.le hc1
  refine ⟨h, δ^2, hh, pow_pos hδ 2, ?_⟩
  intro n P hP hPS z hz hG
  have hz0 : 0 < z := ha.trans_le hz.1
  have hδz : δ ≤ z/2 := by linarith only [hδ1,hz.1]
  have hδlt : δ < z := by linarith
  have hw : 0 < z-δ := sub_pos.mpr hδlt
  have hdrop : 2*h*(2*P.totalFirstMoment+(z-δ)) ≤ δ*(z-δ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (show 2*P.totalFirstMoment+(z-δ) ≤ 2*S+1 by linarith [hz.2]) (by positivity : 0 ≤ 2*h)
    have h2 : 2*h*(2*S+1) = δ*(a/2) := by
      unfold h
      linarith only [congrArg (fun q : ℝ => δ*q) hcc]
    exact h1.trans (h2.trans_le
      (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hδ.le))
  have hB : P.totalFirstMoment / (z/2) ≤ S / (a/2) :=
    (div_le_div_of_nonneg_right hPS (by positivity : 0 ≤ z/2)).trans
      (div_le_div_of_nonneg_left hS (half_pos ha) (by linarith [hz.1]))
  have hG' : scalarGap P 1 (z-δ) ≤ D*δ^2 := by
    have hx := lowerCoefficient_gap P hP hz0 hδ.le hδz
    have hl := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*δ^2) ha hz.1
    unfold D
    rw [add_mul, div_mul_eq_mul_div]
    linarith only [hx, hl, hG]
  have hG'' : scalarGap P 1 (z-δ) / h ≤ r^3/128 := by
    apply (div_le_iff₀ hh).mpr
    have hstep := (lt_div_iff₀ (by positivity : 0 < 128*D)).mp hδ3
    unfold h
    linarith only [hG', mul_lt_mul_of_pos_right hstep hδ]
  have hhz := hsmall.trans hδz
  apply mass_of_duration_floor P hP hδ hδlt hh hhz hdrop hr hr1 hB hrB hG''
  let b := upperCut P z h
  let hb := upperCut_ge P hP hz0.le hhz
  let Q := shiftedRows P b h hb
  have hQ := shift_integrable P hP hh.le hb
  let π := Q.valuePolicy hQ zero_le_one hw.le
  have hopt : π.scalarObjective Q 1 (z-δ) = optimalScalarValue Q 1 (z-δ) :=
    Q.valuePolicy_optimal hQ zero_lt_one hw.le
  have hf := optimal_duration_floor Q π hQ hw ht (by linarith [hz.1]) hopt
  have hQG : scalarGap Q 1 (z-δ) ≤ scalarGap P 1 (z-δ) + h :=
    shifted_gap_upper P hP hh.le hb hw.le
  have hGsmall : scalarGap P 1 (z-δ) ≤ h := by
    have hr3 : r^3 ≤ 1 := pow_le_one₀ hr.le hr1
    exact ((div_le_iff₀ hh).mp hG'').trans
      (mul_le_of_le_one_left hh.le (by linarith))
  have h1 : scalarGap Q 1 (z-δ) / t ≤ r^2/256 := by
    apply (div_le_iff₀ ht).mpr
    linarith only [hQG,hGsmall,hsmall,hδ4]
  have h2 : 2*t/(z-δ) ≤ r^2/256 := by
    apply (div_le_iff₀ hw).mpr
    have hl := mul_le_mul_of_nonneg_left (show a/2 ≤ z-δ by linarith [hz.1]) (sq_nonneg r)
    linarith only [ht2,hl]
  change optimalCompetitiveRatio - r^2/128 ≤ π.expectedDuration Q
  linarith only [hf,h1,h2]

end

end ProphetSecretary.FixedHorizon
