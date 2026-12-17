import ProphetSecretary.FixedHorizon.UpperSelected

/-!
# Sample-selected finite-horizon reach gain

This applies uniformly over measurable selectors, including those that
use independent validation data. Probabilities and expectations use the
true reservoir distribution and a fresh auxiliary law.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n k : ℕ} {Seed : Type} [MeasurableSpace Seed]

def acceptedGap (P : Instance n) (Z : Reservoir n k × Seed → ℝ) (κ d : ℝ) :
    Set (Reservoir n k × Seed) := {p | scalarGap P 1 (Z p) ≤ κ*d^2}

lemma acceptedGap_measurable (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) (hz : ∀ p, 0 ≤ Z p) (κ d : ℝ) :
    MeasurableSet (acceptedGap P Z κ d) := by
  have hm := P.measurable_scalarValue_coefficients hP (W := fun _ => 1) measurable_const
    hZ (fun _ => zero_le_one) hz
  exact measurableSet_le (hm.sub (measurable_const.mul (measurable_const.add hZ))) measurable_const

def errorRate (P : Instance n) (lo : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((8/lo) * (empiricalCandidateRegretConstant lo (1/2) * P.totalFirstMoment *
    (1+P.totalFirstMoment)/(k:ℝ)))

lemma selected_gain_pointwise (P Q : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hM : P.expectedMaximum ≤ 1/64) (i : Fin n)
    {z d s M lo A : ℝ} (hs : s ∈ Ioo (0:ℝ) (1/4)) (hd : 0 < d)
    (hlo : 0 < lo) (hZ : z ∈ Icc lo (1/4:ℝ)) (hd0 : d ≤ lo/8) (hM0 : 1 ≤ M)
    (hA : A ≤ ∫ ω, lateDifference P z d (2*s) ω ∂P.worldLaw (Measure.dirac ())) :
    let width := 8*M*Real.sqrt (n:ℝ)
    let π := countRule Q z d s width
    s * (A - timeError P Q (z+d) - (1+1/s)*timeError P Q (z-d)) -
      (2*d/lo)/M^2 ≤
    width * (π.reachProbability P coinLaw i - π.meanDuration P coinLaw) := by
  have hz : d < z := by linarith [hZ.1]
  have hp : 0 < z+d := by linarith
  have hstep : 1 - (z-d)/(z+d) ≤ 2*d/lo := by
    rw [show 1 - (z-d)/(z+d) = 2*d/(z+d) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) hlo (by linarith [hZ.1])
  have hu : s + (1-(z-d)/(z+d)) ≤ 1 := by
    have hh : 2*d/lo ≤ 1/4 := (div_le_iff₀ hlo).mpr (by linarith)
    linarith [hs.2]
  have hresp := response_transfer P Q hP hQ hM hs.1 hd.le hz (by linarith [hZ.2,hZ.1])
  have hcount := countRule_quantitative P Q hQ i hd.le hz ⟨hs.1.le,by linarith [hs.2]⟩ hM0 hu
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hMpos : 0 < M := by linarith
  have hwidth : 0 < 8*M*Real.sqrt (n:ℝ) := by positivity
  have hcount' := (div_le_iff₀ hwidth).mp hcount
  rw [mul_comm _ (8*M*Real.sqrt (n:ℝ))] at hcount'
  refine le_trans (sub_le_sub ?_ (div_le_div_of_nonneg_right hstep (sq_nonneg M))) hcount'
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  linarith only [hresp,hA]

theorem selected_count_gain {lo S μ : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
    (hS : 0 ≤ S) (hμ : 0 < μ) :
    ∃ s κ d₀ : ℝ, s ∈ Ioo (0:ℝ) (1/4) ∧ 0 < κ ∧ 0 < d₀ ∧ d₀ ≤ lo/8 ∧
      ∀ (n : ℕ) (P : Instance n), (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) →
      P.totalFirstMoment ≤ S → μ ≤ P.expectedMaximum → P.expectedMaximum ≤ 1/64 →
      ∀ (k : ℕ) [NeZero k] (Seed : Type) [MeasurableSpace Seed]
        (ν : Measure Seed) [IsProbabilityMeasure ν] (Z : Reservoir n k × Seed → ℝ),
      Measurable Z → (∀ p, Z p ∈ Icc lo (1/4:ℝ)) →
      ∀ d ∈ Ioc (0:ℝ) d₀, ∀ M : ℝ, 1 ≤ M → ∀ i : Fin n,
      let D := (P.reservoirLaw k).prod ν
      let width := 8*M*Real.sqrt (n:ℝ)
      s * (κ*d*D.real (acceptedGap P Z κ d) - (2+1/s)*errorRate P (lo/2) k) -
          (2*d/lo)/M^2 ≤
        width * ∫ p, frozenGain P i Z d s width p ∂D := by
  obtain ⟨s,κ,d₀,hs,hκ,hd₀,hdmax,htrue⟩ := late_duration_response hlo hl hS hμ
  refine ⟨s,κ,d₀,hs,hκ,hd₀,hdmax,?_⟩
  intro n P hcap hPS hm hM k _ Seed _ ν hν Z hZ hRange d hd M hM0 i
  letI : IsProbabilityMeasure (P.reservoirLaw k) := P.reservoirLaw_probability k
  let D := (P.reservoirLaw k).prod ν
  let width := 8*M*Real.sqrt (n:ℝ)
  let W := acceptedGap P Z κ d
  let F := W.indicator (fun _ => κ*d)
  let Zp := fun p => Z p + d
  let Zm := fun p => Z p - d
  have hP := P.integrable_maximum_of_bounded hcap
  have hdz := hd.2.trans hdmax
  have hlow (p) := (hRange p).1
  have hhigh (p) := (hRange p).2
  have hdz' (p) : d ≤ Z p := by linarith [hlow p,hd.1]
  have hZ0 (p) := hlo.le.trans (hlow p)
  have hW : MeasurableSet W := acceptedGap_measurable P hP hZ hZ0 κ d
  have hF : Integrable F D := (integrable_const _).indicator hW
  have hzP : ∀ p, Zp p ∈ Icc (lo/2) (1/2:ℝ) := by
    intro p
    unfold Zp
    constructor <;> linarith [hlow p,hhigh p,hd.1]
  have hzM : ∀ p, Zm p ∈ Icc (lo/2) (1/2:ℝ) := by
    intro p
    unfold Zm
    constructor <;> linarith [hlow p,hhigh p,hd.1]
  have hp := selected_empirical_time_error P hcap ν (Z := Zp) (hZ.add measurable_const)
    (half_pos hlo) (by linarith) hzP
  have hminus := selected_empirical_time_error P hcap ν (Z := Zm) (hZ.sub measurable_const)
    (half_pos hlo) (by linarith) hzM
  have hG := frozenGain_integrable P i hZ hd.1.le hdz' s width D
  have hpoint (p : Reservoir n k × Seed) :
      s * (F p - fitError P Zp p - (1+1/s)*fitError P Zm p) - (2*d/lo)/M^2 ≤
        width * frozenGain P i Z d s width p := by
    apply selected_gain_pointwise P _ hP (totalEmpiricalInstance_integrable p.1) hM i
      hs hd.1 hlo (hRange p) hdz hM0
    by_cases hw : p ∈ W
    · rw [show F p = κ*d from Set.indicator_of_mem hw _]
      exact htrue n P hcap hPS hm _ (hRange p) d hd hw
    · rw [show F p = 0 from Set.indicator_of_notMem hw _]
      apply integral_nonneg
      intro ω
      unfold lateDifference
      split
      · exact sub_nonneg.mpr (P.cappedValueRule_stoppingTime_mono_duration hP none zero_lt_one
          ((half_pos hlo).le.trans (hzM p).1) (show Z p - d ≤ Z p + d by linarith [hd.1]) ω.1 ω.2.1 Finset.univ)
      · exact le_rfl
  have hi := integral_mono
    ((((hF.sub hp.1).sub (hminus.1.const_mul (1+1/s))).const_mul s).sub
      (integrable_const ((2*d/lo)/M^2))) (hG.const_mul width) hpoint
  rw [integral_sub' (((hF.sub hp.1).sub (hminus.1.const_mul (1+1/s))).const_mul s)
    (integrable_const _), integral_const_mul,
    integral_sub' (hF.sub hp.1) (hminus.1.const_mul _), integral_sub' hF hp.1,
    integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hi
  have hFmean : (∫ p, F p ∂D) = D.real W * (κ*d) :=
    (integral_indicator_const _ hW).trans (smul_eq_mul _ _)
  rw [hFmean] at hi
  have h1 : (∫ p, fitError P Zp p ∂D) ≤ errorRate P (lo/2) k := hp.2
  have h2 : (∫ p, fitError P Zm p ∂D) ≤ errorRate P (lo/2) k := hminus.2
  have hs0 := hs.1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+1/s by positivity)
  change s * (κ*d*D.real W - (2+1/s)*errorRate P (lo/2) k) - (2*d/lo)/M^2 ≤
    width * ∫ p, frozenGain P i Z d s width p ∂D
  linarith only [hi, mul_le_mul_of_nonneg_left h1 hs0.le, mul_le_mul_of_nonneg_left h3 hs0.le]

end

end ProphetSecretary.FixedHorizon
