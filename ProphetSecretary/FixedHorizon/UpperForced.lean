import ProphetSecretary.FixedHorizon.UpperHybrid
import ProphetSecretary.Model.DurationThreshold

/-!
# The two forced branches

For a fixed empirical instance and a fixed selected weight these are concrete
online threshold policies. The conditional result works for every design
instance Q and every online distribution P, including Q different from P.
-/

open MeasureTheory Set
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

/-- A policy with coefficient z through time s and coefficient w afterwards. -/
def forcedThreshold (Q : Instance n) (z w s : ℝ) :
    Unit → ℝ → Fin n → History n → ℝ :=
  fun _ t j H => Q.valueThreshold 1 (if t ≤ s then z else w) (unseen H) t j

def forced (Q : Instance n) (z w s : ℝ) : Policy Unit n :=
  cappedHistoryThresholdPolicy (forcedThreshold Q z w s)

lemma forced_measurable (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (s : ℝ) :
    (forced Q z w s).IsMeasurable := by
  apply cappedHistoryThresholdPolicy_isMeasurable
  let Ω := Unit × (ℝ × (Fin n × (ℝ × History n)))
  have ht : Measurable (fun r : Ω => r.2.1) := by fun_prop
  have hH : Measurable (fun r : Ω => unseen r.2.2.2.2) :=
    measurable_unseen.comp (by fun_prop)
  have hi : Measurable (fun r : Ω => r.2.2.1) := by fun_prop
  have hmap := hH.prodMk (hi.prodMk ht)
  have h1 := (Q.valueThreshold_jointMeasurable hQ zero_le_one hz).comp hmap
  have h2 := (Q.valueThreshold_jointMeasurable hQ zero_le_one hw).comp hmap
  have he : Measurable (fun r : Ω => if r.2.1 ≤ s then
      Q.valueThreshold 1 z (unseen r.2.2.2.2) r.2.1 r.2.2.1 else
      Q.valueThreshold 1 w (unseen r.2.2.2.2) r.2.1 r.2.2.1) :=
    Measurable.ite (measurableSet_le ht (measurable_const (a := s))) h1 h2
  convert he using 1
  funext ω
  unfold forcedThreshold
  split <;> rfl

lemma forced_common (Q : Instance n) (z hi lo s : ℝ) :
    agreeThrough s (forced Q z hi s) (forced Q z lo s) := by
  intro r t i x H ht
  simp only [forced, cappedHistoryThresholdPolicy, forcedThreshold, if_pos ht]

lemma forced_order (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (z s : ℝ) {hi lo : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    (ω : World n Unit) :
    stop (forced Q z lo s) ω ≤ stop (forced Q z hi s) ω := by
  apply cappedHistoryThresholdPolicy_stoppingTime_mono
  intro i _
  unfold forcedThreshold
  split
  · exact le_rfl
  · exact Q.cappedValueThreshold_mono_duration hQ none zero_lt_one hlo hord _ _ _

lemma forced_domination (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (s : ℝ) (i : Fin n) (ω : World n Unit) :
    stop (forced Q z w s) ω ≤ pending (forced Q z w s) i ω := by
  let π := forced Q z w s
  let x := ω.1
  let u := ω.2.1
  apply (π.le_stoppingTime_iff ω.2.2 (Finset.univ.erase i) x u _).mpr
  refine ⟨π.stoppingTime_le_one _ _ _ _, ?_⟩
  intro j hj
  apply π.stoppingTime_le_of_accepted
  obtain ⟨_,hacc⟩ := (π.mem_accepted _ _ _ _ _).mp hj
  apply (π.mem_accepted _ _ _ _ _).mpr
  refine ⟨Finset.mem_univ j, ?_⟩
  simp only [Policy.action, π, forced, cappedHistoryThresholdPolicy, forcedThreshold,
    decide_eq_true_eq] at hacc ⊢
  have hc : 0 ≤ (if u j ≤ s then z else w) := by split <;> assumption
  have hle := Q.valueThreshold_monotone hQ zero_lt_one hc () (u j) j _ _
    (show j ∈ unseen (history Finset.univ x u (u j)) by simp [unseen, history])
    (unseen_subset_pending x u i (u j))
  exact hacc.imp_right (fun hy => ⟨hy.1, hle.trans hy.2⟩)

def countRule (Q : Instance n) (z d s width : ℝ) : Policy (Unit × ℝ) n :=
  hybrid s width (forced Q z (z+d) s) (forced Q z (z-d) s)

lemma countRule_measurable (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {z d : ℝ} (hd : 0 ≤ d) (hz : d ≤ z) (s width : ℝ) :
    (countRule Q z d s width).IsMeasurable :=
  hybrid_measurable s width
    (forced_measurable Q hQ (hd.trans hz) (by linarith) s)
    (forced_measurable Q hQ (hd.trans hz) (by linarith) s)

/-- Exact count-sensitive reach inequality for the implemented two-threshold
policy. The right side uses the model's actual reach event and stopping time. -/
theorem countRule_reach_gain (P Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (i : Fin n)
    {z d s width : ℝ} (hd : 0 ≤ d) (hz : d ≤ z)
    (hs : s ∈ Icc (0 : ℝ) 1) (hw : 8 ≤ width) :
    let hi := forced Q z (z+d) s
    let lo := forced Q z (z-d) s
    let ν := Measure.dirac ()
    let π := countRule Q z d s width
    s * (∫ ω, stop hi ω - stop lo ω ∂P.worldLaw ν) -
      (∫ ω : World n Unit, (if |centeredCount s ω.2.1| ≤ width / 8 then (0 : ℝ) else 1) *
        (stop hi ω - stop lo ω) ∂P.worldLaw ν) ≤
    width * (π.reachProbability P (ν.prod Instance.uniformClock) i -
      π.meanDuration P (ν.prod Instance.uniformClock)) := by
  have h1 := hd.trans hz
  have h2 : 0 ≤ z+d := add_nonneg h1 hd
  have h3 := sub_nonneg.mpr hz
  exact hybrid_reach_gain P (Measure.dirac ()) i
    (forced_measurable Q hQ h1 h2 s) (forced_measurable Q hQ h1 h3 s) hs hw
    (forced_common Q z (z+d) (z-d) s)
    (Filter.Eventually.of_forall (forced_order Q hQ z s h3 (by linarith)))
    (Filter.Eventually.of_forall (forced_domination Q hQ h1 h2 s i))
    (Filter.Eventually.of_forall (forced_domination Q hQ h1 h3 s i))

end

end ProphetSecretary.FixedHorizon
