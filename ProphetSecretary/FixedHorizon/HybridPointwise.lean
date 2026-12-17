import ProphetSecretary.FixedHorizon.HybridLoss

/-! # Potential losses at the three possible coefficients -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable section

variable {n : ℕ}

def rawLoss (P Q : Instance n) (z : ℝ) (i : Fin n) (ω : World n (Unit × ℝ)) :=
  (fullRule Q z).arrivalBellmanLoss P 1 z () ω.1 ω.2.1 i

lemma count_action (Q : Instance n) (z d s width : ℝ) (i : Fin n)
    (ω : World n (Unit × ℝ)) :
    ∃ w ∈ ({z,z+d,z-d} : Set ℝ),
      (countRule Q z d s width).action ω.2.2 Finset.univ ω.1 ω.2.1 i =
        (clippedRule Q w).action () Finset.univ ω.1 ω.2.1 i := by
  let H := history Finset.univ ω.1 ω.2.1 (ω.2.1 i)
  by_cases h : ω.2.1 i ≤ s
  · refine ⟨z,by simp,?_⟩
    simp only [Policy.action,countRule,hybrid,clippedRule,forced,cappedHistoryThresholdPolicy,
      forcedThreshold,if_pos h,ite_self]
  by_cases hb : ω.2.2.2 ≤ plusProbability width (countAtSplit s H)
  · refine ⟨z+d,by simp,?_⟩
    unfold H at hb
    simp only [Policy.action,countRule,hybrid,clippedRule,forced,cappedHistoryThresholdPolicy,
      forcedThreshold,if_neg h,if_pos hb,ite_self]
  · refine ⟨z-d,by simp,?_⟩
    unfold H at hb
    simp only [Policy.action,countRule,hybrid,clippedRule,forced,cappedHistoryThresholdPolicy,
      forcedThreshold,if_neg h,if_neg hb,ite_self]

theorem count_loss_pointwise (P Q : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hM : P.expectedMaximum ≤ 1/64)
    {z d : ℝ} (hz : 0 < z) (hz' : z ≤ 1/4) (hd : 0 ≤ d) (hd' : d ≤ z/8)
    (s width : ℝ) (i : Fin n) (ω : World n (Unit × ℝ))
    (hx : 0 ≤ ω.1 i) (hu : ω.2.1 i ∈ Ico (0:ℝ) 1) :
    (countRule Q z d s width).arrivalBellmanLoss P 1 z ω.2.2 ω.1 ω.2.1 i ≤
      2 * (rawLoss P Q z i ω + rawLoss P Q (z+d) i ω + rawLoss P Q (z-d) i ω) +
        bandCost P z (4*d/z) i ω := by
  obtain ⟨w,hw,hact⟩ := count_action Q z d s width i ω
  simp only [mem_insert_iff,mem_singleton_iff] at hw
  have hw1 : |z-w| ≤ d := by
    rcases hw with rfl | rfl | rfl <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hw2 : 0 < w := by linarith only [hd',hz,(abs_le.mp hw1).2]
  have hw3 : w ≤ 1/2 := by linarith only [hd',hz',(abs_le.mp hw1).1]
  have ha : 4*d/z ≤ 1/2 := (div_le_iff₀ hz).mpr (by linarith)
  have hrel := relative_loss hx (show 0 ≤ 4*d/z by positivity) ha
    (arrival_relative_change P hP hz hw2.le hw1 ω.1 ω.2.1 i)
    ((clippedRule Q w).action () Finset.univ ω.1 ω.2.1 i)
  have hsum : rawLoss P Q w i ω ≤ rawLoss P Q z i ω + rawLoss P Q (z+d) i ω +
      rawLoss P Q (z-d) i ω := by
    have hnn (b : ℝ) : 0 ≤ rawLoss P Q b i ω :=
      (fullRule Q b).arrivalBellmanLoss_nonnegative _ _ _ _ _ _ _
    rcases hw with h|h|h <;> rw [h] <;> linarith only [hnn z,hnn (z+d),hnn (z-d)]
  have hcomp := (clipped_loss P Q hP hQ hM hw2 hw3 _ _ i hu).trans hsum
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hcomp (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  simp only [Policy.arrivalBellmanLoss,hact,one_mul,bandCost]
  exact hrel

def omitCoin (ω : World n (Unit × ℝ)) : World n Unit := (ω.1,ω.2.1,ω.2.2.1)

lemma omitCoin_measurePreserving (P : Instance n) :
    MeasurePreserving omitCoin (P.worldLaw coinLaw) (P.worldLaw (Measure.dirac ())) :=
  (MeasurePreserving.id P.valuesLaw).prod ((MeasurePreserving.id (Instance.clocksLaw n)).prod
    (measurePreserving_fst (μ := Measure.dirac ()) (ν := Instance.uniformClock)))

lemma rawLoss_integral (P Q : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {z : ℝ} (hz : 0 ≤ z) (i : Fin n) :
    Integrable (rawLoss P Q z i) (P.worldLaw coinLaw) ∧
      (∫ ω, rawLoss P Q z i ω ∂P.worldLaw coinLaw) =
        ∫ u, candidateLossMean Q P hQ z hz i u ∂Instance.clocksLaw n := by
  let π := fullRule Q z
  have hπ : π.IsMeasurable := Q.valueThreshold_policy_isMeasurable hQ zero_le_one hz
  let f := fun ω : World n Unit => π.arrivalBellmanLoss P 1 z () ω.1 ω.2.1 i
  have hI : Integrable f (P.worldLaw (Measure.dirac ())) :=
    π.integrable_arrivalBellmanLoss hπ P hP (Measure.dirac ()) zero_lt_one hz i
  have hmp := omitCoin_measurePreserving P
  refine ⟨hmp.integrable_comp_of_integrable hI, ?_⟩
  exact (hmp.hasLaw.integral_comp hI.aestronglyMeasurable).trans
    (canonical_arrivalLoss_candidate_integral Q P hQ hP z hz i).2

end

end ProphetSecretary.FixedHorizon
