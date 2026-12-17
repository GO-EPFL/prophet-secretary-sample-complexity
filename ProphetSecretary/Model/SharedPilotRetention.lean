import ProphetSecretary.Model.SharedPilotScale
import ProphetSecretary.Model.OuterFirstPositive
import ProphetSecretary.Model.OuterTaggedMaximum

/-!
# The retained law at an ordered pair of pilot cutoffs

The tagged scale is above the tagged minimum cutoff. Its upper-tail
probability controls the numerical tails of the retained maximum, even
when the original distributions have atoms at the scale.
-/

open MeasureTheory Set
open scoped Classical NNReal

namespace ProphetSecretary.Model.Instance
open ProphetSecretary.Probability
variable {n : ℕ}

lemma retained_scale_tail_bounds (P : Instance n) (t s : ℝ × ℝ)
    (hts : (toLex t : TaggedValue)≤toLex s) (hs : 0≤s.1) :
    (P.retainedAtTag t).valuesLaw.real {x | s.1<maximum x}≤1-P.taggedVoidProbability s ∧
    1-P.taggedVoidProbability s≤(P.retainedAtTag t).valuesLaw.real {x | s.1≤maximum x} := by
  have hM := P.taggedRetainedValues_measurePreserving t
  have hVoid := P.taggedVoidEvent_probability s
  have hComp : P.taggedValuesLaw.real (taggedVoidEvent s)ᶜ=1-P.taggedVoidProbability s := by
    rw [probReal_compl_eq_one_sub (measurableSet_taggedVoidEvent s),hVoid]
  have hStrict : (P.retainedAtTag t).valuesLaw.real {x | s.1<maximum x}=
      P.taggedValuesLaw.real {z | s.1<maximum (fun i => retainAboveTag t (z i))} := by
    rw [← hM.map_eq,map_measureReal_apply hM.measurable (measurableSet_lt measurable_const measurable_maximum)]
    rfl
  have hClosed : (P.retainedAtTag t).valuesLaw.real {x | s.1≤maximum x}=
      P.taggedValuesLaw.real {z | s.1≤maximum (fun i => retainAboveTag t (z i))} := by
    rw [← hM.map_eq,map_measureReal_apply hM.measurable (measurableSet_le measurable_const measurable_maximum)]
    rfl
  rw [hStrict,hClosed,← hComp]
  constructor
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz hNone
    have hBound : maximum (fun i => retainAboveTag t (z i))≤s.1 := by
      apply maximum_le _ hs
      intro i
      have hsi := hNone i
      have hV : (z i).1≤s.1 := le_of_not_gt (fun hi => hsi (Or.inl hi))
      unfold retainAboveTag
      split_ifs
      · exact hV
      · exact hs
    exact not_lt_of_ge hBound hz
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz
    obtain ⟨i,hi⟩ : ∃ i, taggedAbove s (z i) := by
      simpa only [Set.mem_compl_iff,taggedVoidEvent,Set.mem_setOf_eq,not_forall,not_not] using hz
    have ht : taggedAbove t (z i) := by
      rw [taggedAbove_iff_lex_lt] at hi ⊢
      exact hts.trans_lt hi
    have hsv : s.1≤(z i).1 := hi.elim le_of_lt (fun h => h.1.le)
    exact hsv.trans (by simpa only [retainAboveTag,if_pos ht] using le_maximum (fun j => retainAboveTag t (z j)) i)

/-- Both branches of the shared-pilot scale comparison. -/
theorem retained_sharedPilot_scale (P : Instance n) (hP : Integrable maximum P.valuesLaw)
    (t s : ℝ × ℝ) (hts : (toLex t : TaggedValue)≤toLex s) (hs : 0≤s.1)
    (hq : 1/512≤1-P.taggedVoidProbability s ∧ 1-P.taggedVoidProbability s≤1/128) :
    let B : ℝ≥0 := ⟨s.1,hs⟩
    (0<s.1 → 1/65536≤((P.retainedAtTag t).cap (sharedPilotCap B)).expectedMaximum/(sharedPilotCap B:ℝ) ∧
      ((P.retainedAtTag t).cap (sharedPilotCap B)).expectedMaximum/(sharedPilotCap B:ℝ)≤1/64 ∧
      (sharedPilotCap B:ℝ)≤65536*((P.retainedAtTag t).cap (sharedPilotCap B)).expectedMaximum) := by
  dsimp only
  intro hB
  have hT := P.retained_scale_tail_bounds t s hts hs
  exact (P.retainedAtTag t).sharedPilot_scale_bounds (P.retainedAtTag_integrable_maximum hP t)
    ⟨s.1,hs⟩ hB (hT.1.trans hq.2) (hq.1.trans hT.2)

/-- The first-positive policy retains a fraction `127/128` whenever the
chance of any positive offer is at most `1/128`. -/
theorem firstPositivePolicy_sharedPilot_reward (P : Instance n)
    (hP : Integrable maximum P.valuesLaw)
    (hRare : P.valuesLaw.real {x | 0<maximum x}≤1/128) :
    (127/128:ℝ)*P.expectedMaximum≤(firstPositivePolicy n).expectedReward P := by
  have hReach (i : Fin n) : (127/128:ℝ)≤(firstPositivePolicy n).rule.reachProbability P (Measure.dirac ()) i := by
    have h := firstPositiveRule_reach_lower P (Measure.dirac ()) i
    change (127/128:ℝ)≤(firstPositiveRule Unit n).reachProbability P (Measure.dirac ()) i
    linarith only [h,hRare]
  rw [firstPositivePolicy_expectedReward P hP]
  calc
    (127/128:ℝ)*P.expectedMaximum≤(127/128:ℝ)*P.totalFirstMoment :=
      mul_le_mul_of_nonneg_left (P.expectedMaximum_le_totalFirstMoment hP) (by norm_num)
    _=∑ i, (∫ x, x ∂P.law i)*(127/128:ℝ) := by
      rw [Instance.totalFirstMoment,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _≤∑ i, (∫ x, x ∂P.law i)*(firstPositivePolicy n).rule.reachProbability P (Measure.dirac ()) i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hReach i) (integral_nonneg_of_ae (P.nonnegative i))

end ProphetSecretary.Model.Instance
