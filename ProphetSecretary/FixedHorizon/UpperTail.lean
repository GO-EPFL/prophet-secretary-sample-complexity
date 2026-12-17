import ProphetSecretary.FixedHorizon.UpperRotation

/-!
# Integrating the duration comparison on a count event

Rotation by η after s preserves the centered count pointwise. The positive
part of the branch difference on any exceptional count event thus costs at
most η times the probability of that event.
-/

open MeasureTheory Set
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def shifted (s η : ℝ) (ω : World n Unit) : World n Unit :=
  (ω.1, (fun j => rotateAfter s η (ω.2.1 j)), ω.2.2)

lemma shifted_preserving (P : Instance n) {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hu : s + η ≤ 1) :
    let μ := P.worldLaw (Measure.dirac ())
    MeasurePreserving (shifted s η) μ μ :=
  (MeasurePreserving.id _).prod
    ((measurePreserving_pi _ _ (fun _ : Fin n => rotateAfter_preserving hs hη hu)).prod
      (MeasurePreserving.id _))

def countTail (n : ℕ) (s width : ℝ) : Set (World n Unit) :=
  {ω | ¬ |centeredCount s ω.2.1| ≤ width / 8}

lemma measurable_countTail (n : ℕ) (s width : ℝ) :
    MeasurableSet (countTail n s width) := by
  have hm : Measurable (fun ω : World n Unit => centeredCount s ω.2.1) :=
    (centeredCount_measurable s).comp (measurable_fst.comp measurable_snd)
  exact (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const).compl

theorem tail_integral (P Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z s lo hi : ℝ} (hz : 0 ≤ z) (hlo : 0 < lo) (hord : lo ≤ hi)
    (hs : 0 ≤ s) (hu : s + (1 - lo / hi) ≤ 1) (width : ℝ) :
    let μ := P.worldLaw (Measure.dirac ())
    (∫ ω : World n Unit, (if |centeredCount s ω.2.1| ≤ width / 8 then (0 : ℝ) else 1) *
      (stop (forced Q z hi s) ω - stop (forced Q z lo s) ω) ∂μ) ≤
    (1 - lo / hi) * μ.real (countTail n s width) := by
  let η := 1 - lo / hi
  let μ := P.worldLaw (Measure.dirac ())
  let E := countTail n s width
  let a := stop (forced Q z hi s)
  let b := stop (forced Q z lo s)
  have hhi := hlo.trans_le hord
  have hη : 0 ≤ η := sub_nonneg.mpr ((div_le_one hhi).mpr hord)
  have hmap := shifted_preserving P hs hη hu
  have he : MeasurableSet E := measurable_countTail n s width
  have ha : Integrable a μ := P.integrable_worldTime _ _ (forced_measurable Q hQ hz hhi.le s) _
  have hb : Integrable b μ := P.integrable_worldTime _ _ (forced_measurable Q hQ hz hlo.le s) _
  have hleft : Integrable (E.indicator a) μ := ha.indicator he
  have hright : Integrable (E.indicator b) μ := hb.indicator he
  have hconst : Integrable (E.indicator (fun _ => η)) μ := (integrable_const _).indicator he
  have hcomp := hmap.integrable_comp_of_integrable hleft
  have hpoint : ∀ᵐ ω ∂μ, E.indicator a (shifted s η ω) ≤
      E.indicator b ω + E.indicator (fun _ => η) ω := by
    filter_upwards [P.world_clocks_mem_unitInterval (Measure.dirac ())] with ω hω
    have hE : shifted s η ω ∈ E ↔ ω ∈ E := by
      simp only [E, countTail, mem_setOf_eq, shifted, rotated_count hη]
    by_cases hωE : ω ∈ E
    · rw [indicator_of_mem (hE.mpr hωE), indicator_of_mem hωE, indicator_of_mem hωE]
      exact forced_rotation Q hQ z s hz hlo hord ω.1 ω.2.1 (fun i => (hω i).1)
    · rw [indicator_of_notMem (mt hE.mp hωE), indicator_of_notMem hωE,
          indicator_of_notMem hωE, add_zero]
  have hineq := integral_mono_ae hcomp (hright.add hconst) hpoint
  have hchange := integral_map (μ := μ) hmap.measurable.aemeasurable
    (show AEStronglyMeasurable (E.indicator a) (μ.map (shifted s η)) by
      rw [hmap.map_eq]
      exact hleft.aestronglyMeasurable)
  rw [hmap.map_eq] at hchange
  change (∫ ω, E.indicator a (shifted s η ω) ∂μ) ≤
    ∫ ω, (E.indicator b + E.indicator (fun _ => η)) ω ∂μ at hineq
  rw [← hchange, integral_add' hright hconst, integral_indicator_const η he, smul_eq_mul] at hineq
  have heq : (fun ω : World n Unit =>
      (if |centeredCount s ω.2.1| ≤ width / 8 then (0 : ℝ) else 1) * (a ω - b ω)) =
      E.indicator a - E.indicator b := by
    funext ω
    simp only [Pi.sub_apply, E, countTail, Set.indicator, mem_setOf_eq]
    split_ifs <;> simp_all only [zero_mul, one_mul, sub_self]
  change (∫ ω : World n Unit,
    (if |centeredCount s ω.2.1| ≤ width / 8 then (0 : ℝ) else 1) * (a ω - b ω) ∂μ) ≤
      η * μ.real E
  rw [heq, integral_sub' hleft hright]
  linarith only [hineq]

/-- The exact finite-horizon gain for a concrete design instance, with the
count event's probability still explicit. -/
theorem countRule_tail_gain (P Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (i : Fin n)
    {z d s width : ℝ} (hd : 0 ≤ d) (hz : d < z)
    (hs : s ∈ Icc (0 : ℝ) 1) (hw : 8 ≤ width)
    (hu : s + (1 - (z-d)/(z+d)) ≤ 1) :
    let hi := forced Q z (z+d) s
    let lo := forced Q z (z-d) s
    let ν := Measure.dirac ()
    let π := countRule Q z d s width
    s * (∫ ω, stop hi ω - stop lo ω ∂P.worldLaw ν) -
      (1 - (z-d)/(z+d)) * (P.worldLaw ν).real (countTail n s width) ≤
    width * (π.reachProbability P (ν.prod Instance.uniformClock) i -
      π.meanDuration P (ν.prod Instance.uniformClock)) := by
  have htail := tail_integral P Q hQ (hd.trans hz.le) (sub_pos.mpr hz)
    (show z-d ≤ z+d by linarith) hs.1 hu width
  exact le_trans (sub_le_sub_left htail _) (countRule_reach_gain P Q hQ i hd hz.le hs hw)

end

end ProphetSecretary.FixedHorizon
