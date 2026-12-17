import ProphetSecretary.FixedHorizon.UpperTraining
import ProphetSecretary.Model.LearnerReachConditioning

/-!
# Jointly measurable selected count rules

The coefficient is an arbitrary measurable function of the first training
block and auxiliary data. The extra uniform used for the count branch is
drawn independently online.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n k : ℕ} [NeZero k] {Seed : Type} [MeasurableSpace Seed]

def selectedForced (Z : Reservoir n k × Seed → ℝ) (offset s : ℝ) :
    Policy (Reservoir n k × Seed) n where
  decide p t j x H :=
    (forced (totalEmpiricalInstance p.1) (Z p) (Z p + offset) s).decide () t j x H

lemma selectedForced_measurable {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    (offset s : ℝ) (hz : ∀ p, 0 ≤ Z p) (hw : ∀ p, 0 ≤ Z p + offset) :
    (selectedForced Z offset s).IsMeasurable := by
  let Ω := (Reservoir n k × Seed) × (ℝ × Fin n × ℝ × History n)
  have ht : Measurable (fun r : Ω => r.2.1) := by fun_prop
  have hH : Measurable (fun r : Ω => unseen r.2.2.2.2) :=
    measurable_unseen.comp (by fun_prop)
  have hi : Measurable (fun r : Ω => r.2.2.1) := by fun_prop
  have hx : Measurable (fun r : Ω => r.2.2.2.1) := by fun_prop
  have hy (i : Fin n) (j : Fin k) : Measurable (fun r : Ω => r.1.1 i j) := by fun_prop
  let c := fun r : Ω => if r.2.1 ≤ s then Z r.1 else Z r.1 + offset
  have hc : Measurable c := Measurable.ite (measurableSet_le ht measurable_const)
    (hZ.comp measurable_fst) ((hZ.comp measurable_fst).add measurable_const)
  have hc0 (r : Ω) : 0 ≤ c r := by
    unfold c
    split
    · exact hz _
    · exact hw _
  have hθ := measurable_totalEmpirical_valueThreshold (y := fun r : Ω => r.1.1)
    (w := fun _ => 1) hy measurable_const hc ht hH hi (fun _ => zero_lt_one) hc0
  apply measurable_to_bool
  change MeasurableSet {r : Ω | (selectedForced Z offset s).decide r.1 r.2.1
    r.2.2.1 r.2.2.2.1 r.2.2.2.2 = true}
  simp only [selectedForced, forced, cappedHistoryThresholdPolicy, forcedThreshold, decide_eq_true_eq]
  exact (measurableSet_eq_fun hx measurable_const).union
    ((measurableSet_lt measurable_const hx).inter (measurableSet_le hθ hx))

def selectedHybrid (Z : Reservoir n k × Seed → ℝ) (d s width : ℝ) :
    Policy ((Reservoir n k × Seed) × ℝ) n :=
  hybrid s width (selectedForced Z d s) (selectedForced Z (-d) s)

lemma selectedHybrid_measurable {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    {d : ℝ} (hd : 0 ≤ d) (hzd : ∀ p, d ≤ Z p) (s width : ℝ) :
    (selectedHybrid Z d s width).IsMeasurable := by
  have hz (p) := hd.trans (hzd p)
  exact hybrid_measurable _ _
    (selectedForced_measurable hZ _ _ hz (fun p => add_nonneg (hz p) hd))
    (selectedForced_measurable hZ _ _ hz (fun p => by linarith [hzd p]))

omit [MeasurableSpace Seed] in
lemma selectedHybrid_decide (Z : Reservoir n k × Seed → ℝ) (d s width : ℝ)
    (p : Reservoir n k × Seed) (coin : ℝ) (t : ℝ) (j : Fin n) (x : ℝ) (H : History n) :
    (selectedHybrid Z d s width).decide (p,coin) t j x H =
      (countRule (totalEmpiricalInstance p.1) (Z p) d s width).decide ((),coin) t j x H := by
  simp only [selectedHybrid, countRule, hybrid, selectedForced, sub_eq_add_neg]

omit [MeasurableSpace Seed] in
lemma selectedHybrid_stop (Z : Reservoir n k × Seed → ℝ) (d s width : ℝ)
    (p : Reservoir n k × Seed) (coin : ℝ) (x u : Fin n → ℝ) :
    (selectedHybrid Z d s width).stoppingTime (p,coin) Finset.univ x u =
      (countRule (totalEmpiricalInstance p.1) (Z p) d s width).stoppingTime ((),coin)
        Finset.univ x u := by
  have heq : (selectedHybrid Z d s width).accepted (p,coin) Finset.univ x u =
      (countRule (totalEmpiricalInstance p.1) (Z p) d s width).accepted ((),coin)
        Finset.univ x u := by
    ext i
    simp only [Policy.mem_accepted, Policy.action, selectedHybrid_decide]
  unfold Policy.stoppingTime Policy.stopTimes
  simp only [heq]

def coinLaw : Measure (Unit × ℝ) := (Measure.dirac ()).prod Instance.uniformClock

instance coinLaw_probability : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance

def frozenGain (P : Instance n) (i : Fin n) (Z : Reservoir n k × Seed → ℝ)
    (d s width : ℝ) (p : Reservoir n k × Seed) : ℝ :=
  let π := countRule (totalEmpiricalInstance p.1) (Z p) d s width
  π.reachProbability P coinLaw i - π.meanDuration P coinLaw

lemma frozenGain_measurable (P : Instance n) (i : Fin n)
    {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    {d : ℝ} (hd : 0 ≤ d) (hzd : ∀ p, d ≤ Z p) (s width : ℝ) :
    Measurable (frozenGain P i Z d s width) := by
  let H := selectedHybrid Z d s width
  let A := Reservoir n k × Seed
  let Ω := A × World n (Unit × ℝ)
  let seed := fun r : Ω => (r.1,r.2.2.2.2)
  let X := fun r : Ω => r.2.1
  let U := fun r : Ω => r.2.2.1
  have hM := selectedHybrid_measurable hZ hd hzd s width
  have hs : Measurable seed := by unfold seed; fun_prop
  have hx (j : Fin n) : Measurable (fun r : Ω => X r j) := by unfold X; fun_prop
  have hu (j : Fin n) : Measurable (fun r : Ω => U r j) := by unfold U; fun_prop
  have hT := H.measurable_stoppingTime hM hs hx hu Finset.univ
  have hR := H.measurable_reachIndicator hM hs hx hu i
  have hm := (hR.stronglyMeasurable.integral_prod_right'
    (ν := P.worldLaw coinLaw)).measurable.sub
      ((hT.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw coinLaw)).measurable)
  convert hm using 1
  funext p
  let π := countRule (totalEmpiricalInstance p.1) (Z p) d s width
  have hπ := countRule_measurable _ (totalEmpiricalInstance_integrable p.1) hd (hzd p) s width
  change π.reachProbability P coinLaw i - π.meanDuration P coinLaw = _
  rw [π.reachProbability_eq_integral_indicator hπ]
  unfold Policy.meanDuration
  congr 1

lemma frozenGain_integrable (P : Instance n) (i : Fin n)
    {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    {d : ℝ} (hd : 0 ≤ d) (hzd : ∀ p, d ≤ Z p) (s width : ℝ)
    (D : Measure (Reservoir n k × Seed)) [IsProbabilityMeasure D] :
    Integrable (frozenGain P i Z d s width) D := by
  apply Integrable.of_bound (frozenGain_measurable P i hZ hd hzd s width).aestronglyMeasurable 1
  filter_upwards [] with p
  let π := countRule (totalEmpiricalInstance p.1) (Z p) d s width
  have hm := countRule_measurable _ (totalEmpiricalInstance_integrable p.1) hd (hzd p) s width
  have hT : π.meanDuration P coinLaw ∈ Icc (0:ℝ) 1 := by
    have hI := P.integrable_worldTime coinLaw π hm Finset.univ
    have h01 := P.worldTime_mem_unitInterval coinLaw π Finset.univ
    exact ⟨integral_nonneg_of_ae (h01.mono fun _ h => h.1),
      (integral_mono_ae hI (integrable_const (1:ℝ)) (h01.mono fun _ h => h.2)).trans_eq (by simp)⟩
  have hq0 : 0 ≤ π.reachProbability P coinLaw i := measureReal_nonneg
  have hq1 : π.reachProbability P coinLaw i ≤ 1 := measureReal_le_one
  rw [Real.norm_eq_abs]
  change |π.reachProbability P coinLaw i - π.meanDuration P coinLaw| ≤ 1
  exact abs_le.mpr ⟨by linarith [hT.2],by linarith [hT.1]⟩

end

end ProphetSecretary.FixedHorizon
