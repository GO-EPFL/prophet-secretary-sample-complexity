import ProphetSecretary.Statistics.DiscretePreparedPolicy
import ProphetSecretary.Statistics.DiscreteRecordRounding

/-!
# Reported validation durations

Rounding the reported stopping times can change the selected policy only
when one of the common uniform validation points crosses a rounded boundary.
The target queries and the empirical block are unchanged.
-/

set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n m J : ℕ} {TSeed PSeed : Type}

noncomputable def discreteReportedCategories (f : ℝ → ℝ) (lo hi : ℝ)
    (estimate : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) : Fin m → Fin (J+2) :=
  fun l => orderedDurationIndex
    (fun j => f (discreteValidationTimes lo hi estimate (discreteOfflineEmpiricalBlock d) (d.2 l).1 j))
    (d.2 l).2

noncomputable def discreteReportedPrepare [NeZero m] (f : ℝ → ℝ) (lo hi : ℝ)
    (targetEstimate : DiscreteTargetEstimator n m TSeed) (policyEstimate : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed) : DiscretePreparation n m J :=
  (discreteOfflineEmpiricalBlock d,discreteSelectedPolicyIndex (discreteReportedCategories f lo hi policyEstimate d)
    (discreteOfflineTarget lo hi targetEstimate d))

lemma discreteReportedPrepare_eq_of_categories [NeZero m] (f : ℝ → ℝ) (lo hi : ℝ)
    (T : DiscreteTargetEstimator n m TSeed) (C : ContinuationEstimator n m PSeed)
    (d : DiscreteOfflineData n m J TSeed PSeed)
    (h : discreteReportedCategories f lo hi C d=discreteOfflineCategories lo hi C d) :
    discreteReportedPrepare f lo hi T C d=discreteOfflinePrepare lo hi T C d := by
  simp only [discreteReportedPrepare,discreteOfflinePrepare,h]

section Measurability
variable [MeasurableSpace TSeed] [MeasurableSpace PSeed]
  (f : ℝ → ℝ) (hf : Measurable f) (lo hi : ℝ)
  (T : DiscreteTargetEstimator n m TSeed) (C : ContinuationEstimator n m PSeed)
  (hT : Measurable (fun p : Reservoir n m × (ℝ × TSeed) => T p.1 p.2.1 p.2.2))
  (hC : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × PSeed))) =>
    C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))

include hf hC in
lemma measurable_discreteReportedCategories :
    Measurable (discreteReportedCategories (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) f lo hi C) := by
  apply measurable_pi_lambda
  intro l
  apply measurable_orderedDurationIndex
  · intro j
    exact hf.comp (measurable_discreteValidationTimes lo hi C hC
      measurable_discreteOfflineEmpiricalBlock (by fun_prop) j)
  · fun_prop

include hf hT hC in
lemma measurable_discreteReportedPrepare [NeZero m] :
    Measurable (discreteReportedPrepare (J:=J) f lo hi T C) := by
  have hQ : Measurable (discreteOfflineEmpiricalBlock (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) (PSeed:=PSeed)) :=
    measurable_discreteOfflineEmpiricalBlock
  have hRT : Measurable (fun d : DiscreteOfflineData n m J TSeed PSeed => d.1.2) := by fun_prop
  have hRho := measurable_computedDiscreteTarget lo hi T hT hQ hRT
  have h := hQ.prodMk (measurable_discreteSelectedPolicyIndex.comp
    ((measurable_discreteReportedCategories f hf lo hi C hC).prodMk hRho))
  convert h using 1
  funext d
  rfl

include hf hC in
lemma discreteReportedCategories_mismatch_probability
    (P : Instance n) (νT : Measure TSeed) (νP : Measure PSeed)
    [IsProbabilityMeasure νT] [IsProbabilityMeasure νP] (δ : ℝ)
    (hRound : ∀ t∈Icc (0:ℝ) 1,f t≤t ∧ t-f t≤δ) :
    (discreteOfflineDataLaw (m:=m) (J:=J) P νT νP).real
      {d | discreteReportedCategories f lo hi C d≠discreteOfflineCategories lo hi C d}≤
      (m:ℝ)*(((J+1:ℕ):ℝ)*δ) := by
  let A := DiscreteFirstInformation n m J TSeed
  let μ := (P.trainingCoordinateLaw m).prod (Measure.pi (fun _ : Fin (J+1) => νT))
  let N := P.worldLaw (policyQueryArrayLaw (n:=n) (J:=J) νP)
  have hCat : Measurable (discreteOfflineCategories (n:=n) (m:=m) (J:=J) (TSeed:=TSeed) lo hi C) := by
    apply measurable_pi_lambda
    intro l
    exact measurable_orderedDurationIndex
      (fun j => measurable_discreteValidationTimes lo hi C hC
        measurable_discreteOfflineEmpiricalBlock (by fun_prop) j) (by fun_prop)
  have hE := (measurableSet_eq_fun
    (measurable_discreteReportedCategories f hf lo hi C hC) hCat).compl
  apply product_event_probability_le μ (Measure.pi (fun _ : Fin m => N.prod Instance.uniformClock)) _ hE
  apply Filter.Eventually.of_forall
  intro a
  let q : Reservoir n m := reservoirCoordinates.symm a.1
  have ht (j : Fin (J+1)) : Measurable (fun ω : World n (PolicyQueryArray n J PSeed) =>
      discreteValidationTimes lo hi C q ω j) :=
    measurable_discreteValidationTimes lo hi C hC measurable_const measurable_id j
  have hBound := discreteRecord_array_mismatch_probability (m:=m) N
    (discreteValidationTimes lo hi C q) (fun ω j => f (discreteValidationTimes lo hi C q ω j))
    ht (fun j => hf.comp (ht j)) δ
    (Filter.Eventually.of_forall (fun ω j => hRound _ (discreteValidationTimes_range lo hi C q ω j)))
  convert hBound using 1
  congr 1
  ext d
  change (discreteReportedCategories f lo hi C (a,d)≠discreteOfflineCategories lo hi C (a,d)) ↔ _
  simp only [discreteReportedCategories,discreteOfflineCategories,discreteOfflineEmpiricalBlock,
    ne_eq,funext_iff,not_forall]
  exact exists_congr (fun l => ne_comm)

end Measurability
end ProphetSecretary.Statistics.Calibration
