import ProphetSecretary.FixedHorizon.CompressionScalarBand
import ProphetSecretary.FixedHorizon.JackpotKernel

/-! # Cauchy envelope for the actual continuation near the candidate's value -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

/-- A monotone gap with a uniform lower increment on a set has a virtual
zero, even when a deletion jump skips the entire threshold band. -/
lemma virtual_center {S : Set ℝ} {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (slope : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → a*(v-u) ≤ g v-g u) :
    ∃ r : ℝ, ∀ u ∈ S, a * |u-r| ≤ |g u| := by
  let A := (fun u => u - |g u|/a) '' S
  have hp (u : ℝ) (hu : u ∈ S) (v : ℝ) (hv : v ∈ S) :
      u - |g u|/a ≤ v + |g v|/a := by
    rw [sub_le_iff_le_add,add_assoc,← add_div,← sub_le_iff_le_add',le_div_iff₀ ha]
    rcases le_total u v with h | h
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le,
        abs_nonneg (g v),abs_nonneg (g u)]
    · nlinarith only [slope v hv u hu h, le_abs_self (g u),neg_le_abs (g v)]
  by_cases hS : S.Nonempty
  · obtain ⟨u,hu⟩ := hS
    have hb : BddAbove A := ⟨u + |g u|/a,by
      rintro _ ⟨v,hv,rfl⟩
      exact hp v hv u hu⟩
    refine ⟨sSup A,fun v hv => ?_⟩
    have hupp : sSup A ≤ v + |g v|/a := by
      refine csSup_le (s := A) ⟨_,⟨u,hu,rfl⟩⟩ ?_
      rintro _ ⟨x,hx,rfl⟩
      exact hp x hx v hv
    have hlow : v - |g v|/a ≤ sSup A := le_csSup hb ⟨v,hv,rfl⟩
    rw [mul_comm,← le_div_iff₀ ha]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact ⟨0,fun u hu => (hS ⟨u,hu⟩).elim⟩

/-- On the last 2x/z time units, a continuation above x/2 supplies a local
slope depending only on the means of identities still pending at the entrance. -/
theorem jackpot_actual_slope {n : ℕ} (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z x : ℝ} (hz : 0 < z)
    (hx : 0 < x) (i : Fin n) (u : Fin n → ℝ)
    (t r : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (htr : t ≤ r) (hlate : 1 - r ≤ 2*x/z)
    (hlevel : x/2 ≤ outsideContinuation P z i u r) :
    z*x/(4*(lateMass (marginalMeans P) (2*x/z) u + x)) * (r-t) ≤
      outsideContinuation P z i u t - outsideContinuation P z i u r := by
  let B := otherUnseen u i r
  let Q := P.restrictTo B
  let s := lateMass (marginalMeans P) (2*x/z) u
  have hs : 0 ≤ s := lateMass_nonneg (marginalMeans_nonneg P) _ _
  have ht0 := sub_nonneg.mpr ht.2
  have hr0 := sub_nonneg.mpr hr.2
  have hmean : Q.totalFirstMoment ≤ s := by
    change (∑ j : Fin B.card, marginalMeans P (stateEmbedding B j)) ≤ _
    rw [sum_stateEmbedding]
    change (∑ j ∈ B, marginalMeans P j) ≤ ∑ j, if 1-2*x/z ≤ u j then marginalMeans P j else 0
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => marginalMeans_nonneg P j)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (show 1-2*x/z ≤ r by linarith only [hlate]) (Finset.mem_filter.mp hj).2⟩
  rw [outsideContinuation,max_eq_right hr0] at hlevel
  have hv : x/2 ≤ optimalScalarValue Q 1 (z*(1-r)) := hlevel
  have hQ := P.restrictTo_integrable_maximum B hP
  let π := Q.valuePolicy hQ zero_le_one (mul_nonneg hz.le hr0)
  have hD : x/(4*(s+x)) ≤ π.expectedDuration Q := by
    have hl := hv.trans (Q.valuePolicy_value_le_duration hQ zero_lt_one (mul_nonneg hz.le hr0))
    have hcoef : 2 * 1 * Q.totalFirstMoment + z * (1-r) ≤ 2*(s+x) := by
      nlinarith only [hmean, (le_div_iff₀ hz).mp hlate]
    have hupper := hl.trans (mul_le_mul_of_nonneg_left hcoef (π.expectedDuration_nonnegative Q))
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hupper]
  have hstep := Q.remainingHorizon_support hQ zero_lt_one hz.le ht0 hr0
  have hsub := P.optimalScalarValue_restrictTo_mono hP (otherUnseen_antitone u i htr)
    zero_le_one (mul_nonneg hz.le ht0)
  have hstep' : optimalScalarValue Q 1 (z*(1-r)) + z*((1-t)-(1-r))*π.expectedDuration Q ≤
      optimalScalarValue (P.restrictTo (otherUnseen u i t)) 1 (z*(1-t)) := hstep.trans hsub
  rw [outsideContinuation, outsideContinuation, max_eq_right ht0, max_eq_right hr0]
  change z*x/(4*(s+x))*(r-t) ≤ optimalScalarValue _ _ _ - optimalScalarValue Q _ _
  have hmul := mul_le_mul_of_nonneg_left hD (mul_nonneg hz.le (sub_nonneg.mpr htr))
  rw [show z * (r-t) * (x/(4*(s+x))) = z*x/(4*(s+x))*(r-t) by ring] at hmul
  apply hmul.trans
  rw [show r-t = (1-t)-(1-r) by ring]
  exact le_sub_iff_add_le'.mpr hstep'

theorem jackpot_actual_center {n : ℕ} (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z x : ℝ} (hz : 0 < z)
    (hx : 0 < x) (i : Fin n) (u : Fin n → ℝ) :
    ∃ r : ℝ, ∀ t ∈ Icc (0:ℝ) 1, 1 - t ≤ 2*x/z →
      x/2 ≤ outsideContinuation P z i u t →
      z*x/(4*(lateMass (marginalMeans P) (2*x/z) u + x)) * |t-r| ≤
        |x - outsideContinuation P z i u t| := by
  let S := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ 1-t ≤ 2*x/z ∧ x/2 ≤ outsideContinuation P z i u t}
  let g := fun t => x - outsideContinuation P z i u t
  let a := z*x/(4*(lateMass (marginalMeans P) (2*x/z) u + x))
  have h0 := lateMass_nonneg (marginalMeans_nonneg P) (2*x/z) u
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨r,hr⟩ := virtual_center (S := S) (g := g) ha (by
    intro t ht s hs hts
    have hslope := jackpot_actual_slope P hP hz hx i u t s ht.1 hs.1 hts hs.2.1 hs.2.2
    unfold g a
    linarith only [hslope])
  exact ⟨r,fun t ht h1 h2 => hr t ⟨ht,h1,h2⟩⟩

end ProphetSecretary.FixedHorizon
