import ProphetSecretary.FixedHorizon.UpperMesh
import ProphetSecretary.FixedHorizon.RuntimeCoupling
import ProphetSecretary.FixedHorizon.ValidationMoments
import ProphetSecretary.Statistics.CalibratedCoefficientGrid

/-! # Adjacent duration means for the mixed rule

A common trajectory uses the same offset at each candidate for both
coefficients. Three comparisons of the unshifted threshold family suffice.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Validation
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration ProphetSecretary.Probability

noncomputable section
variable {n m J : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

open ProphetSecretary.FixedHorizon.Runtime

lemma nearUnion_measurable (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MeasurableSet (nearUnion Q a b) :=
  MeasurableSet.iUnion (nearAction_measurable Q hQ ha hab)

lemma mixed_adjacent (P Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {a b lo d : ℝ} (hlo : 0 < lo) (ha : lo ≤ a) (hab : a ≤ b)
    (hd : 0 ≤ d) (hd' : d ≤ lo/2) (s width p : ℝ) :
    (mixedRule Q b d s width p).meanDuration P mixedLaw -
      (mixedRule Q a d s width p).meanDuration P mixedLaw ≤
      3 * (n:ℝ) * ((b-a)/(lo/2)) := by
  have hda : d ≤ a := by linarith
  apply (Policy.meanDuration_sub_le_disagreement _ _
    (mixedRule_measurable Q hQ hd (hda.trans hab) s width p)
    (mixedRule_measurable Q hQ hd hda s width p) P mixedLaw).trans
  let A := (Unit × ℝ) × ℝ
  let D := P.worldLaw mixedLaw
  let f : World n A → World n Unit := fun ω => (ω.1,ω.2.1,())
  have hf : MeasurePreserving f D (P.worldLaw (Measure.dirac ())) := by
    have hunit : MeasurePreserving (fun _ : A => ()) mixedLaw (Measure.dirac ()) :=
      ⟨measurable_const,by simp⟩
    exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hunit)
  let E := fun t => f ⁻¹' nearUnion Q (a+t) (b+t)
  have hE (t : ℝ) (ht : -d ≤ t) : D.real (E t) ≤ (n:ℝ)*((b-a)/(lo/2)) := by
    have hm := nearUnion_measurable Q hQ (a:=a+t) (b:=b+t) (by linarith) (by linarith)
    have hmap := hf.measure_preimage hm.nullMeasurableSet
    unfold E Measure.real
    rw [hmap]
    exact (nearUnion_probability P Q hQ (a:=a+t) (b:=b+t) (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by
        rw [add_sub_add_right_eq_sub]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) (by linarith))
        (Nat.cast_nonneg _))
  have hu : D.real (E 0 ∪ E d ∪ E (-d)) ≤ 3 * (n:ℝ) * ((b-a)/(lo/2)) := by
    refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans ?_)
    linarith only [hE 0 (by linarith),hE d (by linarith),hE (-d) le_rfl]
  refine (measureReal_mono ?_).trans hu
  rintro ω ⟨i,hi⟩
  let H := history Finset.univ ω.1 ω.2.1 (ω.2.1 i)
  let t := offset d s width p ω.2.2 (ω.2.1 i) H
  have hact (c : ℝ) :
      (mixedRule Q c d s width p).action ω.2.2 Finset.univ ω.1 ω.2.1 i =
      decide (ω.1 i = 1 ∨ 0 < ω.1 i ∧ Q.continuationAtArrival 1 (c+t) ω.1 ω.2.1 i ≤ ω.1 i) := by
    unfold Policy.action
    rw [mixed_decide]
    simp only [canonicalCappedPolicy,cappedHistoryThresholdPolicy,canonicalCappedThreshold_at_arrival]
    rfl
  rw [hact b,hact a] at hi
  have ht : t = 0 ∨ t = d ∨ t = -d := offset_cases _ _ _ _ _ _ _
  have ha0 : 0 ≤ a+t := by rcases ht with h|h|h <;> linarith
  have hcmp : Q.continuationAtArrival 1 (a+t) ω.1 ω.2.1 i ≤
      Q.continuationAtArrival 1 (b+t) ω.1 ω.2.1 i := by
    rw [Q.continuationAtArrival_eq_threshold zero_lt_one, Q.continuationAtArrival_eq_threshold zero_lt_one,
      one_mul, one_mul]
    exact Q.cappedValueThreshold_mono_duration hQ none zero_lt_one ha0 (by linarith : a+t ≤ b+t) _ _ _
  have hmem : ω ∈ E t := by
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change Q.continuationAtArrival 1 (a+t) ω.1 ω.2.1 i ≤ ω.1 i ∧
        ω.1 i < Q.continuationAtArrival 1 (b+t) ω.1 ω.2.1 i
    constructor
    · by_contra h
      have h' := mt (le_trans hcmp) h
      simp only [h,h',and_false,or_false,ne_eq,not_true_eq_false] at hi
    · by_contra! h
      simp only [h,hcmp.trans h,and_true,ne_eq,not_true_eq_false] at hi
  rcases ht with h|h|h
  · exact Or.inl (Or.inl (h ▸ hmem))
  · exact Or.inl (Or.inr (h ▸ hmem))
  · exact Or.inr (h ▸ hmem)

def grid (lo : ℝ) (J : ℕ) (j : Fin (J+1)) := familyCoefficient lo (1/4) J j.val

lemma grid_range {lo : ℝ} (hl : lo ≤ 1/4) (j : Fin (J+1)) :
    grid lo J j ∈ Icc lo (1/4:ℝ) := familyCoefficient_range hl J j.val

lemma grid_mono {lo : ℝ} (hl : lo ≤ 1/4) : Monotone (grid lo J) :=
  fun _ _ h => familyCoefficient_monotone hl J h

lemma grid_first (lo : ℝ) (J : ℕ) : grid lo J 0 = lo := familyCoefficient_zero _ _ _

lemma grid_last (lo : ℝ) (hJ : 0 < J) : grid lo J (Fin.last J) = 1/4 :=
  familyCoefficient_last _ _ hJ

end

end ProphetSecretary.FixedHorizon.Validation
