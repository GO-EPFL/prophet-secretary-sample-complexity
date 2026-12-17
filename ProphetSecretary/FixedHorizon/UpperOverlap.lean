import ProphetSecretary.Model.ExcessOverlap
import ProphetSecretary.Model.TruncatedReward
import ProphetSecretary.Reach.StrictComparison

/-!
# Simultaneous threshold exceedances

The Bernoulli indicators are themselves an independent instance. Their maximum
is the indicator of at least one threshold exceedance. A large sum of tail
probabilities must therefore entail either overlap or a large single row.
-/

open MeasureTheory Set
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def eligible (b : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ := if b i < x then 1 else 0

lemma measurable_eligible (b : Fin n → ℝ) (i : Fin n) : Measurable (eligible b i) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma eligible_nonneg (b : Fin n → ℝ) (i : Fin n) (x : ℝ) : 0 ≤ eligible b i x := by
  unfold eligible
  split <;> norm_num

def eligibilityInstance (P : Instance n) (b : Fin n → ℝ) : Instance n :=
  P.mapValues (eligible b) (measurable_eligible b)
    (fun i => Filter.Eventually.of_forall (eligible_nonneg b i))

def rowMass (P : Instance n) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  (P.law i).real (Ioi (b i))

def totalMass (P : Instance n) (b : Fin n → ℝ) : ℝ := ∑ i, rowMass P b i

lemma rowMass_nonneg (P : Instance n) (b : Fin n → ℝ) (i : Fin n) :
    0 ≤ rowMass P b i := measureReal_nonneg

lemma eligibility_mean (P : Instance n) (b : Fin n → ℝ) (i : Fin n) :
    (∫ x, x ∂(eligibilityInstance P b).law i) = rowMass P b i := by
  have h := integral_map (μ := P.law i) (measurable_eligible b i).aemeasurable
    aestronglyMeasurable_id
  refine h.trans ?_
  simpa only [rowMass, eligible, Set.indicator, Pi.one_apply, mem_Ioi, id_eq] using
    (integral_indicator_one (μ := P.law i) (measurableSet_Ioi (a := b i)))

lemma eligible_bound (P : Instance n) (b : Fin n → ℝ) :
    ∀ i, ∀ᵐ x ∂(eligibilityInstance P b).law i, x ≤ 1 := by
  intro i
  apply (ae_map_iff (measurable_eligible b i).aemeasurable measurableSet_Iic).mpr
  filter_upwards [] with x
  unfold eligible
  split <;> norm_num

theorem eligibility_overlap (P : Instance n) (b : Fin n → ℝ) :
    let A := totalMass P b
    let U := (eligibilityInstance P b).expectedMaximum
    U ≤ A ∧ A^2 - (A+2)*(A-U) ≤ ∑ i, (rowMass P b i)^2 := by
  let Q := eligibilityInstance P b
  have hQ := Q.integrable_maximum_of_bounded (eligible_bound P b)
  have hm := Q.expectedMaximum_le_totalFirstMoment hQ
  have h := Q.sum_squared_means_ge_overlap zero_le_one (eligible_bound P b)
  have hsum : Q.totalFirstMoment = totalMass P b :=
    Finset.sum_congr rfl fun i _ => eligibility_mean P b i
  rw [hsum] at h hm
  change Q.expectedMaximum ≤ _ ∧ _ ≤ _
  refine ⟨hm, ?_⟩
  simpa only [Q, eligibility_mean, mul_one] using h

/-- A row with large probability forces a nonnegligible cubic contribution.
This pointwise version of Young's inequality avoids division by the row mass. -/
lemma masses_square_le (P : Instance n) (b : Fin n → ℝ) (r : ℝ) :
    2*r * (∑ i, (rowMass P b i)^2) ≤
      (∑ i, (rowMass P b i)^3) + r^2 * totalMass P b := by
  rw [totalMass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [mul_nonneg (rowMass_nonneg P b i) (sq_nonneg (rowMass P b i - r))]

/-- Quantitative tightness test. It applies in particular when the candidate
mass A is compared with the prescribed small constant 2r. -/
lemma early_mass_bound {A U B sq cube r C T G : ℝ}
    (hA : 0 ≤ A) (hB : A ≤ B) (hU : U ≤ A)
    (hr : 0 < r)
    (hrB : 2*r*(B+2) ≤ 32*C)
    (hcollision : A^2 - (A+2)*(A-U) ≤ sq)
    (hYoung : 2*r*sq ≤ cube + r^2*A)
    (hselection : T*A + cube/32 ≤ C*U + G)
    (hnear : C-T ≤ r^2/128) (hsmall : G ≤ r^3/128) :
    A ≤ 2*r := by
  have h1 := mul_le_mul_of_nonneg_left hcollision (show 0 ≤ 2*r by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (show 2*r*(A+2) ≤ 32*C by nlinarith only [hrB,hB,hr]) (sub_nonneg.mpr hU)
  have h3 := mul_le_mul_of_nonneg_right hnear hA
  by_contra hbad
  have hh : 2*r < A := lt_of_not_ge hbad
  have h4 := mul_lt_mul_of_pos_right hh (show 0 < r^2 by positivity)
  have h5 := mul_lt_mul_of_pos_right hh (mul_pos hr (lt_trans (by positivity) hh))
  linarith only [h1,h2,h3,h4,h5,hYoung,hselection,hsmall, pow_pos hr 3]

end

end ProphetSecretary.FixedHorizon
