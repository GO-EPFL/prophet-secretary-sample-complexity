import ProphetSecretary.Statistics.Implementation.DiscreteInputCoupling
import ProphetSecretary.Statistics.DiscreteRankLearner
import ProphetSecretary.Statistics.DiscreteReportedPreparation

/-! # Agreement of validation preparation away from grid collisions -/

set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type}

lemma discreteGridDuration_eq_reported {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi) (hhi : hi≤1/4)
    (N : ℕ) (hN : 0<N) (E : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (x u : Fin n → ℝ) (r : PolicyQueryArray n J PSeed) (U : ℝ)
    (hDistinct : Function.Injective (fun i => uniformGridIndex N hN (u i)))
    (hUnit : ∀ i,u i∈Ico (0:ℝ) 1) (j : Fin (J+1)) :
    discreteRankDuration lo hi E q (x,continuousValidationGridPair N hN u,(r,U)) j=
      terminalClockReport (uniformGridRound N hN)
        (discreteValidationTimes lo hi (discreteClockEstimate (uniformGridRound N hN) E) q (x,u,r) j) := by
  let f := uniformGridRound N hN
  let π := discreteFamilyPolicy lo hi E j
  let Q := discreteFamilyPolicy lo hi (discreteClockEstimate f E) j
  have hu : Function.Injective u := fun _ _ h => hDistinct (congrArg (uniformGridIndex N hN) h)
  have hPair := validationGridPair_eq_ideal hN u hDistinct
  have hSorted : StrictMono (Instance.sortedClocks u) := by
    simpa only [Instance.sortedClocks,if_pos hu,Instance.HasArrivalOrder] using Instance.hasArrivalOrder_arrivalPermutation hu
  have hSU (k : Fin n) : Instance.sortedClocks u k<1 := by
    simpa only [Instance.sortedClocks,if_pos hu] using (hUnit (Instance.arrivalPermutation u k)).2
  have hRem : (fun i => unitRemaining (1-u i))=u := by
    funext i
    simp only [unitRemaining,sub_sub_cancel,min_eq_right (hUnit i).2.le,max_eq_right (hUnit i).1]
  have hTime : Q.stoppingTime (q,r) Finset.univ x u=
      (π.withClockAnnotations f).stoppingTime (q,r) Finset.univ x u := by
    apply (Policy.outcomes_eq_of_actions_eq Q (π.withClockAnnotations f) (q,r) (q,r) Finset.univ x u ?_).2
    intro i
    exact discreteFamilyPolicy_clockRounded hlo hlh hhi f E j (q,r)
      ⟨(hUnit i).1,(hUnit i).2.le⟩
      ⟨(uniformGridRound_bounds N hN ⟨(hUnit i).1,(hUnit i).2.le⟩).1,
        (uniformGridRound_bounds N hN ⟨(hUnit i).1,(hUnit i).2.le⟩).2.1⟩ i (x i) _
  have hReport := π.withClockAnnotations_report_eq_rank f (q,r) (Instance.sortedClocks u)
    hSorted hSU (Instance.arrivalPermutation u) x
  rw [Instance.reconstruct_sorted_arrivalPermutation hu,←hTime] at hReport
  unfold discreteRankDuration continuousValidationGridPair
  rw [hPair]
  unfold discreteValidationTimes
  rw [hRem]
  exact hReport.symm

lemma discreteGridCategories_eq_reported {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi) (hhi : hi≤1/4)
    (N : ℕ) (hN : 0<N) (E : ContinuationEstimator n m PSeed)
    (q : Reservoir n m) (x u : Fin n → ℝ) (r : PolicyQueryArray n J PSeed) {U : ℝ}
    (hDistinct : Function.Injective (fun i => uniformGridIndex N hN (u i)))
    (hUnit : ∀ i,u i∈Ico (0:ℝ) 1) (hU : U∈Ioc (0:ℝ) 1) :
    orderedDurationIndex
      (discreteRankDuration lo hi E q (x,continuousValidationGridPair N hN u,(r,uniformGridUp N hN U)))
      (uniformGridUp N hN U)=
    orderedDurationIndex
      (fun j => terminalClockReport (uniformGridRound N hN)
        (discreteValidationTimes lo hi (discreteClockEstimate (uniformGridRound N hN) E) q (x,u,r) j)) U := by
  let t := discreteRankDuration lo hi E q (x,continuousValidationGridPair N hN u,(r,uniformGridUp N hN U))
  have ht (j : Fin (J+1)) : ∃ k : ℕ,k≤N ∧ t j=(k:ℝ)/(N:ℝ) := by
    apply rankReportedDuration_grid _ _ _ _ _ N hN
    intro k
    have hPair := validationGridPair_eq_ideal hN u hDistinct
    change ∃ a : ℕ,a≤N ∧ (continuousValidationGridPair N hN u).2 k=(a:ℝ)/(N:ℝ)
    unfold continuousValidationGridPair
    rw [hPair]
    exact ⟨(uniformGridIndex N hN (Instance.sortedClocks u k)).val,
      (uniformGridIndex N hN (Instance.sortedClocks u k)).isLt.le,rfl⟩
  have hTimes : t=(fun j => terminalClockReport (uniformGridRound N hN)
      (discreteValidationTimes lo hi (discreteClockEstimate (uniformGridRound N hN) E) q (x,u,r) j)) :=
    funext (fun j => discreteGridDuration_eq_reported hlo hlh hhi N hN E q x u r _ hDistinct hUnit j)
  exact (orderedDurationIndex_uniformGridUp N hN t ht hU).trans (congrArg (fun v => orderedDurationIndex v U) hTimes)

def discreteRawOffline (p : Reservoir n (2*m) × DiscreteRawInput n m J TSeed PSeed) :
    DiscreteOfflineData n m J TSeed PSeed :=
  (splitDiscreteOfflineOnline (p.1,discreteRawToCore p.2)).1

lemma discreteRawOffline_measurePreserving [MeasurableSpace TSeed] [MeasurableSpace PSeed]
    (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed) [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] :
    MeasurePreserving (discreteRawOffline (n:=n) (m:=m) (J:=J))
      ((P.reservoirLaw (2*m)).prod (discreteRawInputLaw νT νP))
      (discreteOfflineDataLaw P νT νP) :=
  measurePreserving_fst.comp ((splitDiscreteOfflineOnline_measurePreserving P νT νP).comp
    ((MeasurePreserving.id (P.reservoirLaw (2*m))).prod (discreteRawToCore_measurePreserving νT νP)))

lemma prepareRankDiscreteCalibration_eq_reported [NeZero m]
    {lo hi : ℝ} (hlo : 0≤lo) (hlh : lo≤hi) (hhi : hi≤1/4) (N : ℕ) (hN : 0<N)
    (T : DiscreteTargetEstimator n m TSeed) (E : ContinuationEstimator n m PSeed)
    (p : Reservoir n (2*m) × DiscreteRawInput n m J TSeed PSeed)
    (hDistinct : ∀ l : Fin m,Function.Injective (fun i => uniformGridIndex N hN ((p.2.2.1 l).1 i)))
    (hUnit : ∀ l i,(p.2.2.1 l).1 i∈Ico (0:ℝ) 1) (hU : ∀ l,(p.2.2.1 l).2.2∈Ioc (0:ℝ) 1) :
    prepareRankDiscreteCalibration lo hi T E (p.1,discreteRawToGrid N hN p.2)=
      discreteReportedPrepare (terminalClockReport (uniformGridRound N hN)) lo hi T
        (discreteClockEstimate (uniformGridRound N hN) E) (discreteRawOffline p) := by
  have hCat : (fun l => orderedDurationIndex
      (discreteRankDuration lo hi E (reservoirCoordinates.symm (trainingAndValidation p.1).1)
        ((trainingAndValidation p.1).2 l,(discreteRawToGrid N hN p.2).2.1 l))
      ((discreteRawToGrid N hN p.2).2.1 l).2.2)=
      discreteReportedCategories (terminalClockReport (uniformGridRound N hN)) lo hi
        (discreteClockEstimate (uniformGridRound N hN) E) (discreteRawOffline p) := by
    funext l
    exact discreteGridCategories_eq_reported hlo hlh hhi N hN E _ _ _ _ (hDistinct l) (hUnit l) (hU l)
  change (reservoirCoordinates.symm (trainingAndValidation p.1).1,discreteSelectedPolicyIndex _ _)=_
  rw [hCat]
  rfl

end ProphetSecretary.Statistics.Calibration
