import ProphetSecretary.FixedHorizon.UpperCrossingProbability
import ProphetSecretary.FixedHorizon.UpperTransfer
import ProphetSecretary.Reach.CappedThresholdComparison

/-!
# The width of an adjacent-coefficient disagreement

For a fixed value and all other clocks, two times at which the lower rule
accepts and the upper rule rejects cannot be separated by more than the
relative change in coefficient. A finite union over identities and the three
possible coefficient offsets suffices for the hybrid.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def coeffBand (Q : Instance n) (a b x : ℝ) (i : Fin n) (u : Fin n → ℝ) :=
  {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ outsideContinuation Q a i u t ≤ x ∧
    x < outsideContinuation Q b i u t}

lemma coeffBand_pair (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (i : Fin n) (u : Fin n → ℝ)
    {t r : ℝ} (ht : t ∈ coeffBand Q a b x i u) (hr : r ∈ coeffBand Q a b x i u)
    (htr : t ≤ r) :
    r - t ≤ (b-a)/b := by
  have hb := ha.trans_le hab
  by_contra hbad
  have hdel := (div_lt_iff₀ hb).mp (not_le.mp hbad)
  have hcoeff : b*(1-r) ≤ a*(1-t) := by
    linarith only [hdel,mul_le_mul_of_nonneg_right hab ht.1.1]
  have hscale := optimalScalarValue_mono (Q.restrictTo (otherUnseen u i r))
    (Q.restrictTo_integrable_maximum _ hQ) zero_le_one
    (mul_nonneg hb.le (sub_nonneg.mpr hr.1.2)) le_rfl hcoeff
  have hdrop := Q.optimalScalarValue_restrictTo_mono hQ (otherUnseen_antitone u i htr)
    zero_le_one (mul_nonneg ha.le (sub_nonneg.mpr ht.1.2))
  have hcmp : outsideContinuation Q b i u r ≤ outsideContinuation Q a i u t := by
    rw [outsideContinuation, outsideContinuation,
      max_eq_right (sub_nonneg.mpr ht.1.2), max_eq_right (sub_nonneg.mpr hr.1.2)]
    exact hscale.trans hdrop
  exact (not_lt_of_ge (hcmp.trans ht.2.1)) hr.2.2

lemma coeffBand_width (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) (i : Fin n) (u : Fin n → ℝ) :
    volume (coeffBand Q a b x i u) ≤ ENNReal.ofReal ((b-a)/b) := by
  apply (Real.volume_le_diam _).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro t ht r hr
  rcases le_total t r with h | h
  · simpa only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using
      coeffBand_pair Q hQ ha hab i u ht hr h
  · simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)] using
      coeffBand_pair Q hQ ha hab i u hr ht h

def nearAction (Q : Instance n) (a b : ℝ) (i : Fin n) : Set (World n Unit) :=
  {ω | Q.continuationAtArrival 1 a ω.1 ω.2.1 i ≤ ω.1 i ∧
    ω.1 i < Q.continuationAtArrival 1 b ω.1 ω.2.1 i}

lemma nearAction_measurable (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i : Fin n) :
    MeasurableSet (nearAction Q a b i) := by
  have hv (c : ℝ) (hc : 0 ≤ c) :
      Measurable (fun ω : World n Unit => Q.continuationAtArrival 1 c ω.1 ω.2.1 i) :=
    Q.measurable_continuationAtArrival hQ zero_lt_one hc (fun j => by fun_prop)
      (fun j => by fun_prop) i
  have hx : Measurable (fun ω : World n Unit => ω.1 i) := by fun_prop
  exact (measurableSet_le (hv a ha.le) hx).inter
    (measurableSet_lt hx (hv b (ha.le.trans hab)))

theorem nearAction_probability (P Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i : Fin n) :
    (P.worldLaw (Measure.dirac ())).real (nearAction Q a b i) ≤ (b-a)/b := by
  have hE := nearAction_measurable Q hQ ha hab i
  have h0 := div_nonneg (sub_nonneg.mpr hab) (ha.le.trans hab)
  have h1 := replacement_bound P i (nearAction Q a b i) univ hE MeasurableSet.univ h0
  rw [probReal_univ, mul_one] at h1
  apply h1
  intro ω
  rw [Set.indicator_of_mem (Set.mem_univ _)]
  have hD : MeasurableSet (Prod.mk ω ⁻¹' ((Instance.replaceClock i) ⁻¹' nearAction Q a b i)) :=
    (hE.preimage (P.replaceClock_measurePreserving (Measure.dirac ()) i).measurable).preimage
    (measurable_const (a := ω) |>.prodMk measurable_id)
  rw [Instance.uniformClock, Measure.restrict_apply hD]
  refine (measure_mono ?_).trans (coeffBand_width Q hQ ha hab (ω.1 i) i ω.2.1)
  intro t ht
  have h := ht.1
  change Q.continuationAtArrival 1 a ω.1 (Function.update ω.2.1 i t) i ≤ ω.1 i ∧
    ω.1 i < Q.continuationAtArrival 1 b ω.1 (Function.update ω.2.1 i t) i at h
  rw [continuationAtArrival_update, continuationAtArrival_update] at h
  exact ⟨ht.2,h⟩

def nearUnion (Q : Instance n) (a b : ℝ) : Set (World n Unit) := ⋃ i, nearAction Q a b i

theorem nearUnion_probability (P Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (P.worldLaw (Measure.dirac ())).real (nearUnion Q a b) ≤ (n:ℝ)*((b-a)/b) := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    nearAction_probability P Q hQ ha hab i)
  simpa only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end

end ProphetSecretary.FixedHorizon
