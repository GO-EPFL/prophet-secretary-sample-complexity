import ProphetSecretary.FixedHorizon.UpperCrossing

/-!
# Probability of a very early threshold disagreement

Integrating a replacement candidate clock first extracts the band width.
The residual values and clocks have independent product laws. In particular
a high candidate value and a large deletion cost on the residual clocks
pay the product of their probabilities.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

lemma replacement_bound (P : Instance n) (i : Fin n) (E B : Set (World n Unit))
    (hE : MeasurableSet E) (hB : MeasurableSet B) {K : ℝ} (hK : 0 ≤ K)
    (hinner : ∀ ω : World n Unit,
      Instance.uniformClock (Prod.mk ω ⁻¹' ((Instance.replaceClock i) ⁻¹' E)) ≤
        B.indicator (fun _ => ENNReal.ofReal K) ω) :
    (P.worldLaw (Measure.dirac ())).real E ≤
      K * (P.worldLaw (Measure.dirac ())).real B := by
  let μ := P.worldLaw (Measure.dirac ())
  have hp := P.replaceClock_measurePreserving (Measure.dirac ()) i
  have hbound : μ E ≤ ENNReal.ofReal K * μ B := by
    calc
      μ E = (μ.prod Instance.uniformClock) ((Instance.replaceClock i) ⁻¹' E) :=
        (hp.measure_preimage hE.nullMeasurableSet).symm
      _ = ∫⁻ ω, Instance.uniformClock (Prod.mk ω ⁻¹' ((Instance.replaceClock i) ⁻¹' E)) ∂μ :=
        Measure.prod_apply (hE.preimage hp.measurable)
      _ ≤ ∫⁻ ω, B.indicator (fun _ => ENNReal.ofReal K) ω ∂μ := lintegral_mono hinner
      _ = ENNReal.ofReal K * μ B := by rw [lintegral_indicator hB, setLIntegral_const]
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at hr
  exact hr

def residualEvent (P : Instance n) (z h a t : ℝ) (i : Fin n) : Set (World n Unit) :=
  {ω | upperCut P z h i < ω.1 i ∨ (a/8 < ω.1 i ∧ h/2 ≤ removedMass P t ω.2.1)}

lemma removedMass_measurable (P : Instance n) (t : ℝ) :
    Measurable (removedMass P t) := by
  unfold removedMass
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

lemma measurable_residualEvent (P : Instance n) (z h a t : ℝ) (i : Fin n) :
    MeasurableSet (residualEvent P z h a t i) := by
  have hx : Measurable (fun ω : World n Unit => ω.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hm : Measurable (fun ω : World n Unit => removedMass P t ω.2.1) :=
    (removedMass_measurable P t).comp (measurable_fst.comp measurable_snd)
  exact (measurableSet_lt measurable_const hx).union
    ((measurableSet_lt measurable_const hx).inter (measurableSet_le measurable_const hm))

lemma residual_probability (P : Instance n) {t h : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (z a : ℝ) (i : Fin n) :
    (P.worldLaw (Measure.dirac ())).real (residualEvent P z h a t i)
      ≤ rowMass P (upperCut P z h) i + (P.law i).real (Ioi (a/8)) *
          (t * P.totalFirstMoment / (h/2)) := by
  let ν := Measure.dirac ()
  let A := {x : Fin n → ℝ | a/8 < x i}
  let B := {u : Fin n → ℝ | h/2 ≤ removedMass P t u}
  let E := {ω : World n Unit | upperCut P z h i < ω.1 i}
  let F := A ×ˢ (B ×ˢ (Set.univ : Set Unit))
  have hA : P.valuesLaw.real A = (P.law i).real (Ioi (a/8)) :=
    (measurePreserving_eval P.law i).measureReal_preimage measurableSet_Ioi.nullMeasurableSet
  have hE : (P.worldLaw ν).real E = rowMass P (upperCut P z h) i :=
    ((measurePreserving_eval P.law i).comp
      (measurePreserving_fst : MeasurePreserving (fun ω : World n Unit => ω.1)
        (P.worldLaw ν) P.valuesLaw)).measureReal_preimage measurableSet_Ioi.nullMeasurableSet
  have hB : (Instance.clocksLaw n).real B ≤ t*P.totalFirstMoment/(h/2) := by
    have hI := integral_removedMass P ht
    have hl := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (removedMass_nonnegative P t)) hI.1 (h/2)
    exact (le_div_iff₀ (by positivity)).mpr
      ((mul_comm _ _).trans_le (hl.trans_eq hI.2))
  have hF : (P.worldLaw ν).real F =
      (P.law i).real (Ioi (a/8)) * (Instance.clocksLaw n).real B := by
    unfold Instance.worldLaw F
    rw [measureReal_prod_prod, measureReal_prod_prod, hA, probReal_univ, mul_one]
  have hsub : residualEvent P z h a t i ⊆ E ∪ F := by
    intro ω hω
    rcases hω with h1 | ⟨h1,h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1,h2,Set.mem_univ _⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hE,hF]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB measureReal_nonneg)

theorem early_crossing_probability (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    {z d t h a S : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : z ≤ 1)
    (hS : P.totalFirstMoment ≤ S) (hd : 0 ≤ d) (hda : d ≤ a/8)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (hh : 0 < h) (hsmall : d + z*t ≤ h/2)
    (i : Fin n) :
    (P.worldLaw (Measure.dirac ())).real (earlyCrossing P z d t i) ≤
      bandConstant a S * d * (rowMass P (upperCut P z h) i +
        (P.law i).real (Ioi (a/8)) * (t * P.totalFirstMoment / (h/2))) := by
  let E := earlyCrossing P z d t i
  let B := residualEvent P z h a t i
  let K := bandConstant a S * d
  have hK := mul_nonneg (bandConstant_pos ha (P.totalFirstMoment_nonnegative.trans hS)).le hd
  have hd' : d < z := by linarith
  refine (replacement_bound P i E B (measurable_earlyCrossing P hP hd hd' _ _)
    (measurable_residualEvent P z h a t i) hK ?_).trans
      (mul_le_mul_of_nonneg_left (residual_probability P ⟨ht.1,by linarith [ht.2]⟩ hh z a i) hK)
  intro ω
  let D := Prod.mk ω ⁻¹' ((Instance.replaceClock i) ⁻¹' E)
  have hD : MeasurableSet D :=
    ((measurable_earlyCrossing P hP hd hd' _ _).preimage
      (P.replaceClock_measurePreserving (Measure.dirac ()) i).measurable).preimage
        (measurable_const.prodMk measurable_id)
  have hloc (v : ℝ) (hv : v ∈ D ∩ Icc (0:ℝ) 1) :=
    crossing_localization P hP ha haz hd (by linarith) ht.2 hsmall i ω hv.2 hv.1
  change Instance.uniformClock D ≤ _
  rw [Instance.uniformClock, Measure.restrict_apply hD]
  by_cases hex : (D ∩ Icc (0:ℝ) 1).Nonempty
  · obtain ⟨v,hv⟩ := hex
    obtain ⟨hx,_,hres⟩ := hloc v hv
    have hB : ω ∈ B := hres.imp_right (fun hm => ⟨by linarith,hm⟩)
    rw [Set.indicator_of_mem hB]
    refine (measure_mono ?_).trans (early_crossing_width P hP ha haz hz hS hd hda i ω.2.1 hx)
    intro r hr
    exact ⟨hr.2,(hloc r hr).2.1⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hex, measure_empty]
    exact bot_le

end

end ProphetSecretary.FixedHorizon
