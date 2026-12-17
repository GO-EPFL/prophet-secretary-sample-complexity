import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The gain from conditioning on the number of unseen identities

The centered count is the number pending minus its mean. Suppressing the candidate
raises this count by its early-arrival indicator. The argument only uses the
indicator's independence from the two pending stopping times. It does not assume
independence of the count and the policy response.
-/

open MeasureTheory Set

namespace ProphetSecretary.FixedHorizon

noncomputable section

/-- The parameter 'width' is chosen as 8 times the count cutoff. -/
def plusProbability (width x : ℝ) : ℝ :=
  max (1 / 4) (min (3 / 4) (1 / 2 + x / width))

def branchAverage (p hi lo : ℝ) : ℝ := p * hi + (1 - p) * lo

lemma plusProbability_mem (width x : ℝ) :
    plusProbability width x ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  unfold plusProbability
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma plusProbability_mono {width : ℝ} (hw : 0 < width) :
    Monotone (plusProbability width) := by
  intro a b hab
  exact max_le_max le_rfl (min_le_min le_rfl
    (add_le_add le_rfl (div_le_div_of_nonneg_right hab hw.le)))

lemma plusProbability_linear {width x : ℝ} (hw : 0 < width)
    (hx : |x| ≤ width / 4) :
    plusProbability width x = 1 / 2 + x / width := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have h1 : -1 / 4 ≤ x / width := (le_div_iff₀ hw).mpr (by linarith)
  have h2 : x / width ≤ 1 / 4 := (div_le_iff₀ hw).mpr (by linarith)
  unfold plusProbability
  rw [min_eq_right (by linarith : 1 / 2 + x / width ≤ 3 / 4),
      max_eq_right (by linarith : 1 / 4 ≤ 1 / 2 + x / width)]

/-- The central range pays one unit per early arrival. Outside that range
the count change still has the correct sign. -/
lemma count_increment {width x e : ℝ} (hw : 8 ≤ width) (he : e ∈ Icc (0 : ℝ) 1) :
    e - (if |x| ≤ width / 8 then (0 : ℝ) else 1) ≤
      width * (plusProbability width (x + e) - plusProbability width x) := by
  obtain ⟨he0, he1⟩ := he
  have hw0 : 0 < width := by linarith
  split_ifs with hx
  · have hxe : |x + e| ≤ width / 4 := by
      have := abs_add_le x e
      rw [abs_of_nonneg he0] at this
      linarith
    rw [plusProbability_linear hw0 hxe, plusProbability_linear hw0 (by linarith : |x| ≤ width / 4)]
    apply le_of_eq
    field_simp
    ring
  · have hmon := plusProbability_mono hw0 (show x ≤ x + e by linarith)
    exact (sub_nonpos.mpr he1).trans (mul_nonneg hw0.le (sub_nonneg.mpr hmon))

/-- A pathwise count comparison, before averaging out the early clock.
Here u,v are the two actual stopping times and a,b the two pending times. -/
theorem branch_reach_pathwise {width x e s u v a b : ℝ}
    (hw : 8 ≤ width) (he : e ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hord : v ≤ u) (hhi : u ≤ a) (hlo : v ≤ b) :
    s * (u - v) + (e - s) * (a - b) -
      (if |x| ≤ width / 8 then (0 : ℝ) else 1) * (u - v) ≤
    width * (branchAverage (plusProbability width (x + e)) a b -
      branchAverage (plusProbability width x) u v) := by
  have hinc := mul_le_mul_of_nonneg_right (count_increment (x := x) hw he)
    (sub_nonneg.mpr hord)
  obtain ⟨hp, hp'⟩ := plusProbability_mem width (x + e)
  obtain ⟨he0, he1⟩ := he
  obtain ⟨hs0, hs1⟩ := hs
  have h1 : e - s ≤ width * plusProbability width (x + e) := by nlinarith
  have h2 : -(e - s) ≤ width * (1 - plusProbability width (x + e)) := by nlinarith
  have hu := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hhi)
  have hv := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hlo)
  unfold branchAverage
  linarith only [hinc, hu, hv]

theorem branch_reach_nonneg {width x e u v a b : ℝ}
    (hw : 8 ≤ width) (he : e ∈ Icc (0 : ℝ) 1)
    (hord : v ≤ u) (hhi : u ≤ a) (hlo : v ≤ b) :
    branchAverage (plusProbability width x) u v ≤
      branchAverage (plusProbability width (x + e)) a b := by
  have hp := plusProbability_mem width (x + e)
  have hmon := plusProbability_mono (show 0 < width by linarith)
    (show x ≤ x + e from le_add_of_nonneg_right he.1)
  have hu := mul_le_mul_of_nonneg_left hhi
    (show 0 ≤ plusProbability width (x + e) by linarith [hp.1])
  have hv := mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ 1 - plusProbability width (x + e) by linarith [hp.2])
  unfold branchAverage
  linarith only [hu, hv, mul_le_mul_of_nonneg_right hmon (sub_nonneg.mpr hord)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integrated gain, expressed with the actual and pending branch averages.
The two independent-clock identities are needed for the pending times only. -/
theorem count_reach_integral {width s : ℝ} {x e u v a b : Ω → ℝ}
    (hw : 8 ≤ width) (hs : s ∈ Icc (0 : ℝ) 1)
    (he : ∀ᵐ ω ∂μ, e ω ∈ Icc (0 : ℝ) 1)
    (hord : ∀ᵐ ω ∂μ, v ω ≤ u ω)
    (hhi : ∀ᵐ ω ∂μ, u ω ≤ a ω) (hlo : ∀ᵐ ω ∂μ, v ω ≤ b ω)
    (hact : Integrable (fun ω => branchAverage (plusProbability width (x ω)) (u ω) (v ω)) μ)
    (hpend : Integrable (fun ω =>
      branchAverage (plusProbability width (x ω + e ω)) (a ω) (b ω)) μ)
    (hgap : Integrable (fun ω => u ω - v ω) μ)
    (hcov : Integrable (fun ω => (e ω - s) * (a ω - b ω)) μ)
    (hindep : (∫ ω, (e ω - s) * (a ω - b ω) ∂μ) = 0)
    (htail : Integrable (fun ω =>
      (if |x ω| ≤ width / 8 then (0 : ℝ) else 1) * (u ω - v ω)) μ) :
    s * (∫ ω, u ω - v ω ∂μ) -
      (∫ ω, (if |x ω| ≤ width / 8 then (0 : ℝ) else 1) * (u ω - v ω) ∂μ) ≤
    width * ((∫ ω, branchAverage (plusProbability width (x ω + e ω)) (a ω) (b ω) ∂μ) -
      (∫ ω, branchAverage (plusProbability width (x ω)) (u ω) (v ω) ∂μ)) := by
  have h := integral_mono_ae (((hgap.const_mul s).add hcov).sub htail)
    ((hpend.sub hact).const_mul width) (by
      filter_upwards [he, hord, hhi, hlo] with ω heω hoω huω hvω
      exact branch_reach_pathwise hw heω hs hoω huω hvω)
  rw [integral_sub' ((hgap.const_mul s).add hcov) htail,
    integral_add' (hgap.const_mul s) hcov, hindep, add_zero, integral_const_mul,
    integral_const_mul, integral_sub' hpend hact] at h
  exact h

end

end ProphetSecretary.FixedHorizon
