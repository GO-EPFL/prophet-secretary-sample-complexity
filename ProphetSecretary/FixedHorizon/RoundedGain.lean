import ProphetSecretary.FixedHorizon.UpperPositive
import Mathlib.Data.Nat.Sqrt

/-! # A public integer scale for the count rule -/
open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable def root (n : ℕ) : ℝ := (Nat.sqrt n : ℝ)+1

lemma root_sq (n : ℕ) : (n:ℝ) ≤ (root n)^2 := by
  unfold root
  exact_mod_cast (show n ≤ (Nat.sqrt n+1)^2 from by
    rw [sq]
    exact (Nat.lt_succ_sqrt n).le)

lemma sqrt_le_root (n : ℕ) : Real.sqrt (n:ℝ) ≤ root n :=
  (Real.sqrt_le_iff.mpr ⟨by unfold root; positivity,root_sq n⟩)

lemma root_sq_upper {n : ℕ} (hn : 0 < n) : (root n)^2 ≤ 4*(n:ℝ) := by
  have ha : (Nat.sqrt n:ℝ)^2 ≤ n := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hb : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold root
  nlinarith only [ha,hb,sq_nonneg ((Nat.sqrt n:ℝ)-1)]

theorem rounded_selected_count_gain {lo S μ : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
    (hS : 0 ≤ S) (hμ : 0 < μ) :
    ∃ s κ d₀ M H c : ℝ, s ∈ Ioo (0:ℝ) (1/4) ∧ 0 < κ ∧ 0 < d₀ ∧ d₀ ≤ lo/8 ∧
      1 ≤ M ∧ 0 < H ∧ 0 < c ∧
      ∀ (n : ℕ) (P : Instance n), (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) →
      P.totalFirstMoment ≤ S → μ ≤ P.expectedMaximum → P.expectedMaximum ≤ 1/64 →
      ∀ (k : ℕ) [NeZero k] (Seed : Type) [MeasurableSpace Seed]
        (ν : Measure Seed) [IsProbabilityMeasure ν] (Z : Reservoir n k × Seed → ℝ),
      Measurable Z → (∀ p, Z p ∈ Icc lo (1/4:ℝ)) →
      ∀ d ∈ Ioc (0:ℝ) d₀, H ≤ (k:ℝ)*d^2 →
      1/2 ≤ ((P.reservoirLaw k).prod ν).real (acceptedGap P Z κ d) →
      ∀ i : Fin n,
      c * d / root n ≤
        ∫ p, frozenGain P i Z d s (8*M*root n) p ∂(P.reservoirLaw k).prod ν := by
  obtain ⟨s,κ,d₀,hs,hκ,hd₀,hdmax,hgain⟩ := selected_count_gain hlo hl hS hμ
  have hs0 := hs.1
  obtain ⟨H,hH,hm⟩ := training_error_small hlo hl hS hκ hs0
  let M := 1+16/(lo*s*κ)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM0 : 0 < M := by linarith
  refine ⟨s,κ,d₀,M,H,s*κ/(32*M),hs,hκ,hd₀,hdmax,hM,hH,by positivity,?_⟩
  intro n P hcap hPS hmin hmax k _ Seed _ ν _ Z hZ hRange d hd hkd hprob i
  have hd0 := hd.1
  have hn0 : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
  have ha := sqrt_le_root n
  let M' := M*root n / Real.sqrt (n:ℝ)
  have hM' : M ≤ M' := (le_div_iff₀ hn).mpr (mul_le_mul_of_nonneg_left ha hM0.le)
  have hx := hgain n P hcap hPS hmin hmax k Seed ν Z hZ hRange d hd M' (hM.trans hM') i
  dsimp only at hx
  rw [show 8*M'*Real.sqrt (n:ℝ) = 8*M*root n by unfold M'; field_simp] at hx
  have ht : (2*d/lo)/M^2 ≤ s*κ*d/8 := by
    rw [div_le_iff₀ (by positivity),div_le_iff₀ hlo]
    have hbig : 16/(lo*s*κ) ≤ M^2 := by
      have hlarge : 16/(lo*s*κ) ≤ M := le_add_of_nonneg_left zero_le_one
      exact hlarge.trans (by nlinarith only [hM])
    have hmul := (div_le_iff₀ (by positivity : 0 < lo*s*κ)).mp hbig
    linarith only [mul_le_mul_of_nonneg_left hmul hd0.le]
  have ht' := (div_le_div_of_nonneg_left (show 0 ≤ 2*d/lo by positivity)
    (sq_pos_of_pos hM0) (pow_le_pow_left₀ hM0.le hM' 2)).trans ht
  apply count_gain_scale hs0 hκ hd0 hprob hM0 (hn.trans_le ha) (hm n k P hPS d hd0 hkd) ht'
  linarith only [hx]

end ProphetSecretary.FixedHorizon
