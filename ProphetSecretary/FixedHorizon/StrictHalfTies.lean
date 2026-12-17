import ProphetSecretary.FixedHorizon.CompressionCensor
import ProphetSecretary.Model.HalfGuarantee
import ProphetSecretary.Model.LawOrder
import ProphetSecretary.Model.TopRankSet
import ProphetSecretary.Model.Jackpot

/-!
# Interpolating an atom at the common cutoff

Keep the original marginal with probability p, and otherwise replace
the tied and lower values by zero. This does not change any excess above
the cutoff, and the new product is dominated in stop-loss order.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal
namespace ProphetSecretary.FixedHorizon.StrictHalf
open Model

variable {n : ℕ}

noncomputable def strictlyAbove (P : Instance n) (t : ℝ) : Instance n :=
  censored P (fun _ => Ioi t) (fun _ => measurableSet_Ioi)

lemma above_int (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ) : Integrable Instance.maximum (strictlyAbove P t).valuesLaw :=
  P.mapValues_integrable_maximum (censoredValue (fun _ => Ioi t))
    (measurable_censoredValue (fun _ => measurableSet_Ioi))
    (fun i => (P.nonnegative i).mono fun _ hx => (censoredValue_mem i hx).1) fun i =>
    (P.integrable_maximum_iff.mp hP i).indicator measurableSet_Ioi

lemma above_qualifier (P : Instance n) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    ((strictlyAbove P t).law i).real (Ici t) = (P.law i).real (Ioi t) := by
  change ((P.law i).map ((Ioi t).indicator id)).real (Ici t) = _
  rw [map_measureReal_apply (measurable_id.indicator measurableSet_Ioi) measurableSet_Ici]
  congr 1
  ext x
  by_cases h : t < x
  · simp [h, h.le]
  · simp [h, not_le.mpr ht]

lemma above_excess (P : Instance n) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    (strictlyAbove P t).excessMean t i = P.excessMean t i := by
  let f := fun a : ℝ => max (a-t) 0
  have hm : Measurable f := (measurable_id.sub_const t).max measurable_const
  change (∫ x, f x ∂(P.law i).map ((Ioi t).indicator id)) = ∫ x, f x ∂P.law i
  rw [integral_map (measurable_id.indicator measurableSet_Ioi).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : t < x
  · simp [h]
  · simp [h, f, max_eq_right (sub_nonpos.mpr (not_lt.mp h)), ht.le]

lemma above_stopLoss (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ) : (strictlyAbove P t).StopLossLE P := by
  intro i b
  let f := fun a : ℝ => max 0 (a-b)
  have hm : Measurable f := measurable_const.max (measurable_id.sub_const b)
  change (∫ x, f x ∂(P.law i).map ((Ioi t).indicator id)) ≤ ∫ x, f x ∂P.law i
  rw [integral_map (measurable_id.indicator measurableSet_Ioi).aemeasurable hm.aestronglyMeasurable]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => le_max_left _ _))
    (integrable_stopLoss _ (P.integrable_maximum_iff.mp hP i) b) ?_
  filter_upwards [P.nonnegative i] with x hx
  apply max_le_max le_rfl
  by_cases h : t < x
  · simp [h]
  · simp [h,hx]

noncomputable def thinTies (P : Instance n) (t : ℝ) (p : unitInterval) : Instance n where
  law i := unitInterval.toNNReal p • P.law i +
    unitInterval.toNNReal (unitInterval.symm p) • (strictlyAbove P t).law i
  probability i := by
    constructor
    simp
  nonnegative i := by
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (P.nonnegative i) _,
      Measure.ae_smul_measure ((strictlyAbove P t).nonnegative i) _⟩

lemma thin_int (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ) (p : unitInterval) : Integrable Instance.maximum (thinTies P t p).valuesLaw := by
  apply (thinTies P t p).integrable_maximum
  intro i
  exact (P.integrable_maximum_iff.mp hP i).smul_measure_nnreal.add_measure
    (((strictlyAbove P t).integrable_maximum_iff.mp (above_int P hP t) i).smul_measure_nnreal)

lemma thin_integral (P : Instance n) (t : ℝ) (p : unitInterval) (i : Fin n)
    (f : ℝ → ℝ) (hf : Integrable f (P.law i)) (hg : Integrable f ((strictlyAbove P t).law i)) :
    (∫ x, f x ∂(thinTies P t p).law i) = (p:ℝ) * (∫ x, f x ∂P.law i) +
      (1-(p:ℝ)) * (∫ x, f x ∂(strictlyAbove P t).law i) := by
  dsimp only [thinTies]
  rw [integral_add_measure hf.smul_measure_nnreal hg.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

lemma thin_dominated (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ) (p : unitInterval) : (thinTies P t p).StopLossLE P := by
  intro i b
  have hi := P.integrable_maximum_iff.mp hP i
  have hi' := (strictlyAbove P t).integrable_maximum_iff.mp (above_int P hP t) i
  unfold stopLoss
  rw [thin_integral _ _ _ _ _ (integrable_stopLoss _ hi b) (integrable_stopLoss _ hi' b)]
  have h := (above_stopLoss P hP t) i b
  unfold stopLoss at h
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.2.2)]

lemma thin_excess (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {t : ℝ} (ht : 0 < t) (p : unitInterval) (i : Fin n) :
    (thinTies P t p).excessMean t i = P.excessMean t i := by
  have hi := P.integrable_maximum_iff.mp hP i
  have hi' := (strictlyAbove P t).integrable_maximum_iff.mp (above_int P hP t) i
  have h1 : Integrable (fun x => max (x-t) 0) (P.law i) :=
    (hi.sub (integrable_const t)).pos_part
  have h2 : Integrable (fun x => max (x-t) 0) ((strictlyAbove P t).law i) :=
    (hi'.sub (integrable_const t)).pos_part
  have he := above_excess P ht i
  unfold Instance.excessMean at he ⊢
  rw [thin_integral _ _ _ _ _ h1 h2, he]
  ring

lemma thin_qualifiers (P : Instance n) {t : ℝ} (ht : 0 < t) (p : unitInterval) :
    ∑ i, ((thinTies P t p).law i).real (Ici t) =
      (p:ℝ) * (∑ i, (P.law i).real (Ici t)) + (1-p.val)*P.tailCount t := by
  rw [Instance.tailCount, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [thinTies]
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    above_qualifier P ht i]
  rfl

theorem exists_thinned (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hcount : 9/10 < P.tailCount 0) :
    ∃ Q : Instance n, ∃ t : ℝ, 0 < t ∧ Integrable Instance.maximum Q.valuesLaw ∧
      Q.StopLossLE P ∧ (∑ i, (Q.law i).real (Ici t)) = 9/10 ∧
      ∀ i, Q.excessMean t i = P.excessMean t i := by
  obtain ⟨t,ht,hlo,hhi⟩ := P.exists_topRank_cut_level (by norm_num) hcount
  let x := P.tailCount t
  let y := ∑ i, (P.law i).real (Ici t)
  have hx : x ≤ 9/10 := hlo
  have hy : 9/10 ≤ y := hhi
  have hp : ∃ p : unitInterval, (p:ℝ)*y+(1-p.val)*x = 9/10 := by
    by_cases hxy : x < y
    · have hd := sub_pos.mpr hxy
      refine ⟨⟨(9/10-x)/(y-x),div_nonneg (sub_nonneg.mpr hx) hd.le,
        (div_le_one hd).mpr (by linarith only [hy])⟩, ?_⟩
      dsimp only
      field_simp
      ring
    · exact ⟨⟨0, by norm_num, by norm_num⟩, by dsimp; linarith only [hx,hy,hxy]⟩
  obtain ⟨p,hp⟩ := hp
  exact ⟨thinTies P t p,t,ht,thin_int P hP t p,thin_dominated P hP t p,
    (thin_qualifiers P ht p).trans hp,thin_excess P hP ht p⟩

end ProphetSecretary.FixedHorizon.StrictHalf
