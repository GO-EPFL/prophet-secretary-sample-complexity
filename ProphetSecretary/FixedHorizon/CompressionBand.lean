import ProphetSecretary.FixedHorizon.CompressionInstance
import ProphetSecretary.Analysis.BandSlopeVolume

/-!
Clock integration for a merged group. The probability of the independent
new clock still being pending is the factor `1 - t` in the integrand.
The slope is needed only on the one-sided disagreement interval.
-/

open MeasureTheory Set
open scoped ENNReal Classical
namespace ProphetSecretary.FixedHorizon

open Model

variable {n : ℕ}

/-- Total mean of identities whose clocks are in the last b units of time. -/
noncomputable def lateMass (a : Fin n → ℝ) (b : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i, if 1 - b ≤ u i then a i else 0

lemma lateMass_nonneg {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (b : ℝ) (u : Fin n → ℝ) :
    0 ≤ lateMass a b u := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact ha i
  · exact le_rfl

private lemma clock_tail_le {b : ℝ} (hb : 0 ≤ b) :
    Instance.uniformClock.real (Ici (1 - b)) ≤ b := by
  rw [Instance.uniformClock, measureReal_restrict_apply measurableSet_Ici]
  have hs : Ici (1 - b) ∩ Icc (0 : ℝ) 1 ⊆ Icc (1 - b) 1 := fun _ hx => ⟨hx.1, hx.2.2⟩
  have hv : volume.real (Icc (1 - b) 1) = b := by
    rw [Measure.real, Real.volume_Icc, sub_sub_cancel, ENNReal.toReal_ofReal hb]
  exact (measureReal_mono hs (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans_eq hv

private lemma integral_late_coordinate (a : ℝ) (i : Fin n) (b : ℝ) :
    (∫ u : Fin n → ℝ, if 1 - b ≤ u i then a else 0 ∂Instance.clocksLaw n) =
      Instance.uniformClock.real (Ici (1 - b)) * a := by
  have h := (measurePreserving_eval (fun _ : Fin n => Instance.uniformClock) i).map_eq
  let f := (Ici (1 - b)).indicator (fun _ => a)
  have hf : Measurable f := measurable_const.indicator measurableSet_Ici
  have eq := integral_map (μ := Instance.clocksLaw n) (φ := Function.eval i)
    (f := f) (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable
  change (Instance.clocksLaw n).map (Function.eval i) = Instance.uniformClock at h
  rw [h] at eq
  rw [← show (∫ x, f x ∂Instance.uniformClock) =
      Instance.uniformClock.real (Ici (1 - b)) * a from
      (integral_indicator_const a measurableSet_Ici).trans (smul_eq_mul _ _), eq]
  rfl

lemma integrable_lateMass (a : Fin n → ℝ) (b : ℝ) :
    Integrable (lateMass a b) (Instance.clocksLaw n) := by
  unfold lateMass
  apply integrable_finsetSum
  intro i _
  exact (integrable_const (a i) : Integrable (fun _ => a i) (Instance.clocksLaw n)).indicator
    (measurableSet_le measurable_const (measurable_pi_apply i))

theorem integral_lateMass_le {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) {b : ℝ} (hb : 0 ≤ b) :
    (∫ u, lateMass a b u ∂Instance.clocksLaw n) ≤ b * ∑ i, a i := by
  unfold lateMass
  rw [integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro i _
    rw [integral_late_coordinate]
    exact mul_le_mul_of_nonneg_right (clock_tail_le hb) (ha i)
  · intro i _
    exact (integrable_const (a i) : Integrable (fun _ => a i) (Instance.clocksLaw n)).indicator
      (measurableSet_le measurable_const (measurable_pi_apply i))

/-- One-sided band in which the outside rule accepts while the rule
with the merged variable pending may prefer to continue. -/
def mergeBand (v : ℝ → ℝ) (x d : ℝ) : Set ℝ :=
  Icc (0 : ℝ) 1 ∩ v ⁻¹' Icc (x - d) x

lemma measurableSet_mergeBand {v : ℝ → ℝ} (hv : Measurable v) (x d : ℝ) :
    MeasurableSet (mergeBand v x d) :=
  measurableSet_Icc.inter (hv measurableSet_Icc)

lemma mergeBand_width {x d z s : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hz : 0 < z)
    (hs : 0 ≤ s) {v : ℝ → ℝ}
    (hfloor : ∀ t ∈ Icc (0 : ℝ) 1, z * (1-t) ≤ v t)
    (hslope : d ≤ x/2 → ∀ t ∈ mergeBand v x d, ∀ r ∈ mergeBand v x d, t ≤ r →
      z * x / (2 * (2*s+x)) * (r-t) ≤ v t - v r) :
    volume.real (mergeBand v x d) ≤ 2*d*(2*s+x)/(z*x) := by
  have hpair (t : ℝ) (ht : t ∈ mergeBand v x d) (r : ℝ) (hr : r ∈ mergeBand v x d)
      (htr : t ≤ r) : r - t ≤ 2*d*(2*s+x)/(z*x) := by
    by_cases hsmall : d ≤ x/2
    · have h1 := hslope hsmall t ht r hr htr
      have h2 : v t - v r ≤ d := by linarith only [ht.2.2, hr.2.1]
      have h3 := h1.trans h2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h3]
    · have hbound : (r-t) * z ≤ 2*d := by
        have := (hfloor t ht.1).trans ht.2.2
        nlinarith only [this, hr.1.2, hz, hsmall]
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hbound hx.le, mul_nonneg hd hs]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply (Real.volume_le_diam _).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro t ht r hr
  rcases le_total t r with htr | hrt
  · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htr), neg_sub] using
      hpair t ht r hr htr
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt)] using
      hpair r hr t ht hrt

theorem integrated_mergeBand_loss {x d z s : ℝ} (hx : 0 < x) (hd : 0 ≤ d)
    (hz : 0 < z) (hs : 0 ≤ s) {v : ℝ → ℝ} (hv : Measurable v)
    (hfloor : ∀ t ∈ Icc (0 : ℝ) 1, z * (1-t) ≤ v t)
    (hslope : d ≤ x/2 → ∀ t ∈ mergeBand v x d, ∀ r ∈ mergeBand v x d, t ≤ r →
      z * x / (2 * (2*s+x)) * (r-t) ≤ v t - v r) :
    (∫ t, (mergeBand v x d).indicator (fun t => d * (1-t)) t ∂Instance.uniformClock)
      ≤ 2*d^2/z^2 * (2*s+x) := by
  have hm := measurableSet_mergeBand hv x d
  have hmono : (∫ t, (mergeBand v x d).indicator (fun t => d * (1-t)) t
      ∂Instance.uniformClock) ≤ ∫ t, (mergeBand v x d).indicator (fun _ => d * (x/z)) t
      ∂Instance.uniformClock := by
    apply integral_mono_of_nonneg
    · filter_upwards with t
      by_cases ht : t ∈ mergeBand v x d
      · rw [Set.indicator_of_mem ht]
        exact mul_nonneg hd (sub_nonneg.mpr ht.1.2)
      · rw [Set.indicator_of_notMem ht]
        exact le_rfl
    · exact (integrable_const _).indicator hm
    · filter_upwards with t
      by_cases ht : t ∈ mergeBand v x d
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hz).mpr
          ((mul_comm _ _).trans_le ((hfloor t ht.1).trans ht.2.2))) hd
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  have heq : mergeBand v x d ∩ Icc (0 : ℝ) 1 = mergeBand v x d :=
    inter_eq_left.mpr (fun _ ht => ht.1)
  rw [integral_indicator_const _ hm, smul_eq_mul, Instance.uniformClock,
    measureReal_restrict_apply hm, heq] at hmono
  apply hmono.trans
  apply (mul_le_mul_of_nonneg_right (mergeBand_width hx hd hz hs hfloor hslope)
    (show 0 ≤ d * (x/z) by positivity)).trans_eq
  field_simp

end ProphetSecretary.FixedHorizon
