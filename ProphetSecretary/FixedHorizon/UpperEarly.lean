import ProphetSecretary.FixedHorizon.UpperCrossingProbability
import ProphetSecretary.FixedHorizon.UpperMassLimit
import ProphetSecretary.FixedHorizon.UpperPending

/-!
# Uniform control of the early part of the response

Each candidate's clock contributes at most its band width times an eligibility
or deletion probability. Both sums can be made small before choosing the
size of the perturbation.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

/-- The event of any early disagreement between the two full optimizers. -/
def crossingUnion (P : Instance n) (z d t : ℝ) : Set (World n Unit) :=
  ⋃ i, earlyCrossing P z d t i

lemma crossingUnion_measurable (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z d : ℝ} (hd : 0 ≤ d) (hz : d < z) (t : ℝ) :
    MeasurableSet (crossingUnion P z d t) :=
  MeasurableSet.iUnion (measurable_earlyCrossing P hP hd hz t)

theorem crossingUnion_probability (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    {z d t h a S : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : z ≤ 1)
    (hS : P.totalFirstMoment ≤ S) (hd : 0 ≤ d) (hda : d ≤ a/8)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (hh : 0 < h) (hsmall : d + z*t ≤ h/2) :
    (P.worldLaw (Measure.dirac ())).real (crossingUnion P z d t) ≤
      bandConstant a S * d * (totalMass P (upperCut P z h) +
        (S / (a/8)) * (t * S / (h/2))) := by
  have hS0 := P.totalFirstMoment_nonnegative
  have hS' := hS0.trans hS
  have ht0 := ht.1
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    early_crossing_probability P hP ha haz hz hS hd hda ht hh hsmall i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (bandConstant_pos ha hS').le hd)
  apply add_le_add le_rfl
  have hm := initial_mass_le P hP (b := fun _ => a/8) (by positivity : 0 < a/8)
    (fun _ => le_rfl)
  have hm' := hm.trans (div_le_div_of_nonneg_right hS (by positivity))
  exact mul_le_mul hm' (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hS ht0) (by positivity)) (by positivity) (by positivity)

theorem small_crossingUnion {a S ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hS : 0 ≤ S) (hε : 0 < ε) :
    ∃ s d₀ G : ℝ, s ∈ Ioo (0 : ℝ) (1/4) ∧ 0 < d₀ ∧ d₀ ≤ a/8 ∧ 0 < G ∧
      ∀ (n : ℕ) (P : Instance n), Integrable Instance.maximum P.valuesLaw →
      P.totalFirstMoment ≤ S → ∀ z ∈ Icc a 1, scalarGap P 1 z ≤ G →
      ∀ d ∈ Icc (0:ℝ) d₀, (P.worldLaw (Measure.dirac ())).real (crossingUnion P z d (2*s)) ≤ ε*d := by
  let B := S/(a/2)+2
  have hB : 0 < B := by unfold B; positivity
  let K := bandConstant a S
  have hK : 0 < K := bandConstant_pos ha hS
  obtain ⟨r,hr,hr'⟩ := exists_between
    (show 0 < min 1 (min (8/B) (ε/(4*K))) by positivity)
  obtain ⟨hr1,hr2⟩ := lt_min_iff.mp hr'
  obtain ⟨hrB,hrK⟩ := lt_min_iff.mp hr2
  have hB' : 2*r*(S/(a/2)+2) ≤ 16 := by
    have hh := (lt_div_iff₀ hB).mp hrB
    unfold B at hh
    linarith
  obtain ⟨h,G,hh,hG,hmass⟩ := initial_mass_small ha ha1 hS hr hr1.le hB'
  let D := S/(a/8)*(2*S/(h/2))
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨s,hs,hs'⟩ := exists_between
    (show 0 < min (1/4) (min (h/8) (r/(1+D))) by positivity)
  obtain ⟨hs1,hs2⟩ := lt_min_iff.mp hs'
  obtain ⟨hsh,hsD⟩ := lt_min_iff.mp hs2
  refine ⟨s, min (a/8) (h/4), G, ⟨hs,hs1⟩, by positivity, min_le_left _ _, hG, ?_⟩
  intro n P hP hPS z hz hzg d hd
  have hda := hd.2.trans (min_le_left _ _)
  have hdh := hd.2.trans (min_le_right _ _)
  have ht : 2*s ∈ Icc (0:ℝ) (1/2) := ⟨by positivity,by linarith⟩
  have hsmall : d+z*(2*s) ≤ h/2 := by
    linarith only [hdh,hsh,mul_le_mul_of_nonneg_right hz.2 (show 0 ≤ 2*s by positivity)]
  refine (crossingUnion_probability P hP ha hz.1 hz.2 hPS hd.1 hda ht hh hsmall).trans ?_
  have hA := hmass n P hP hPS z hz hzg
  have hdel : S/(a/8)*(2*s*S/(h/2)) ≤ r := by
    rw [show S/(a/8)*(2*s*S/(h/2)) = s*D by unfold D; ring]
    linarith only [(lt_div_iff₀ (by positivity : 0 < 1+D)).mp hsD,hs]
  have hk' := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hrK
  have hsum : totalMass P (upperCut P z h) + S/(a/8)*(2*s*S/(h/2)) ≤ 4*r := by
    linarith only [hA,hdel,hr]
  have hleft := mul_le_mul_of_nonneg_left hsum (mul_nonneg hK.le hd.1)
  change K * d * _ ≤ ε*d
  linarith only [hleft, mul_le_mul_of_nonneg_right hk'.le hd.1]

end

end ProphetSecretary.FixedHorizon
