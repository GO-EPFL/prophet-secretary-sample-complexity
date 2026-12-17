import ProphetSecretary.Statistics.Implementation.SharedPilotCountedOnline
import ProphetSecretary.Statistics.SharedPilotRankPolicy

/-! # The stored shared-pilot transformation under rank observation -/
open scoped Classical
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model

theorem countedOnline_eq_rankPolicy {n m : ℕ} (hm : 1≤m) (L : RankLearner n (2*m))
    (p : SharedPilot.Input m L.rankToClock)
    (G : Fin n → Fin n → ℝ → RankHistory n → Bool×ℕ)
    (hG : ∀ k i v H,(G k i v H).1=L.policy.decide
      ((SharedPilot.prepareInput hm L.rankToClock p).displayed,SharedPilot.innerSeed L.rankToClock p) k i v H)
    (k i : Fin n) (value : ℝ) (H : RankHistory n) :
    (SharedPilot.countedOnline (SharedPilot.prepareInput hm L.rankToClock p)
      (SharedPilot.onlineTags L.rankToClock p) G k i value H).1=(SharedPilot.rankPolicy hm L).decide p k i value H := by
  unfold SharedPilot.countedOnline
  rw [SharedPilot.prepareInput_scale,SharedPilot.prepareInput_cutoff]
  by_cases hs : SharedPilot.scaleAt hm L.rankToClock p=0
  · simp only [hs,if_true,SharedPilot.countedRetain_value,SharedPilot.rankPolicy,
      RankPolicy.pullbackValuesBy,SharedPilot.retainedObservation]
    change decide (0<retainAboveTag (SharedPilot.cutoffAt hm L.rankToClock p)
      (value,SharedPilot.onlineTags L.rankToClock p i))=
      (if 0<retainAboveTag (SharedPilot.cutoffAt hm L.rankToClock p)
        (value,SharedPilot.onlineTags L.rankToClock p i) then true else false)
    split <;> simp_all
  · simp only [hs,if_false,SharedPilot.rankPolicy,RankPolicy.pullbackValuesBy]
    rw [hG,SharedPilot.prepareInput_displayed,SharedPilot.countedHistoryDisplay_value]
    simp only [SharedPilot.countedUnitDisplay_value,SharedPilot.displayedObservation,SharedPilot.retainedObservation]
    rfl


end ProphetSecretary.Statistics.SharedPilot
