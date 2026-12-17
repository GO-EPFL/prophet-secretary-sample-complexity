import ProphetSecretary.Model.CandidateTimeAveraging

/-!
# From fixed clocks to the full selection-duration comparison

Clock replacement is averaged only after the deterministic-time comparison.
The final window costs twice its length times the candidate's eligible mean.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- A fixed-clock comparison, together with independent uniform arrivals,
yields the full resampling comparison including its terminal-window loss. -/
theorem Policy.selectionDurationComparison_of_fixedClock (π : Policy Unit n) (hπ : π.IsMeasurable)
    (P : Instance n) (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y)
    (hyB : ∀ a,y a∈Icc (0:ℝ) 1) {s κ : ℝ} (hs0 : 0≤s) (hs1 : s≤1) (hκ : 0≤κ)
    (hFixed : ∀ t : ℝ,0≤t → t≤1-s →
      κ*(∫ z,π.candidateDisagreementWeight i y t z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))≤
        ∫ z : World n Unit×ℝ,|y (z.1.1 i)-y z.2| * π.candidateDurationDifference i t z
          ∂(P.worldLaw (Measure.dirac ())).prod (P.law i)) :
    κ*((∫ z,π.resamplingSelectionVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))-
      2*s*(∫ a,y a ∂P.law i))≤
      ∫ z,π.resamplingDurationVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i) := by
  let μ := (P.worldLaw (Measure.dirac ())).prod (P.law i)
  let A := π.resamplingSelectionVariation i y
  let D := π.resamplingDurationVariation i y
  let E : World n Unit×ℝ → ℝ := fun z => if z.1.2.1 i<1-s then A z else 0
  let L : World n Unit×ℝ → ℝ := fun z => if 1-s≤z.1.2.1 i then A z else 0
  have hAM : Measurable A := π.resamplingSelectionVariation_measurable hπ i y hy
  have hDM : Measurable D := π.resamplingDurationVariation_measurable hπ i y hy
  have hAB : ∀ z,A z∈Icc (0:ℝ) 1 := π.resamplingSelectionVariation_bounds i y hyB
  have hAI : Integrable A μ := Integrable.of_bound hAM.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hAB z).1]; exact (hAB z).2)
  have hDB : ∀ᵐ z ∂μ,D z∈Icc (0:ℝ) 1 := π.resamplingDurationVariation_bounds_ae P i y hyB
  have hDI : Integrable D μ := Integrable.of_bound hDM.aestronglyMeasurable 1
    (hDB.mono fun z hz => by rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2)
  have hTime : Measurable (fun z : World n Unit×ℝ => z.1.2.1 i) := by fun_prop
  have hEarly : MeasurableSet {z : World n Unit×ℝ | z.1.2.1 i<1-s} := measurableSet_lt hTime measurable_const
  have hLate : MeasurableSet {z : World n Unit×ℝ | 1-s≤z.1.2.1 i} := measurableSet_le measurable_const hTime
  have hEM : Measurable E := Measurable.ite hEarly hAM measurable_const
  have hEI : Integrable E μ := hAI.indicator hEarly
  have hLI : Integrable L μ := hAI.indicator hLate
  have hSum : (∫ z,E z ∂μ)+(∫ z,L z ∂μ)=∫ z,A z ∂μ := by
    rw [← integral_add hEI hLI]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change (if z.1.2.1 i<1-s then A z else 0)+(if 1-s≤z.1.2.1 i then A z else 0)=A z
      by_cases ht : z.1.2.1 i<1-s
      · rw [if_pos ht,if_neg (not_le.mpr ht),add_zero]
      · rw [if_neg ht,if_pos (le_of_not_gt ht),zero_add]
  have hScoreM : Measurable (fun z : World n Unit×ℝ => |y (z.1.1 i)-y z.2|) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Function.comp_def] using
      ((hy.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).sub (hy.comp measurable_snd)).norm
  let B : World n Unit×ℝ → ℝ := fun z => if 1-s≤z.1.2.1 i then |y (z.1.1 i)-y z.2| else 0
  have hBI : Integrable B μ := by
    apply Integrable.of_bound (Measurable.ite hLate hScoreM measurable_const).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_abs] using candidateScoreVariation_bound y hyB (z.1.1 i) z.2
      · norm_num
  have hLateBound : (∫ z,L z ∂μ)≤2*s*(∫ a,y a ∂P.law i) := by
    apply le_trans (integral_mono hLI hBI (fun z => ?_)) (P.resampling_terminal_variation (Measure.dirac ()) i hs0 hs1 y hy hyB)
    dsimp only [L,B]
    split_ifs
    · change |y (z.1.1 i)-y z.2| * _≤|y (z.1.1 i)-y z.2|
      apply mul_le_of_le_one_right (abs_nonneg _)
      split_ifs <;> norm_num
    · exact le_rfl
  have hForceE (t : ℝ) (z : World n Unit×ℝ) :
      E (forceCandidateClock i t z)=if t<1-s then π.candidateDisagreementWeight i y t z else 0 := by
    dsimp only [E]
    change (if (Function.update z.1.2.1 i t) i<1-s then A (forceCandidateClock i t z) else 0)=_
    rw [Function.update_self]
    by_cases ht : t<1-s
    · rw [if_pos ht,if_pos ht]
      exact π.resamplingSelectionVariation_forceClock i y t z
    · rw [if_neg ht,if_neg ht]
  have hEAvg : (fun t : ℝ => ∫ z,E (forceCandidateClock i t z) ∂μ)=
      fun t => if t<1-s then (∫ z,π.candidateDisagreementWeight i y t z ∂μ) else 0 := by
    funext t
    simp_rw [hForceE]
    by_cases ht : t<1-s <;> simp only [ht,ite_true,ite_false,integral_zero]
  have hDForce (t : ℝ) (z : World n Unit×ℝ) : D (forceCandidateClock i t z)=
      |y (z.1.1 i)-y z.2| * π.candidateDurationDifference i t z :=
    π.resamplingDurationVariation_forceClock i y t z
  have hDAvg : (fun t : ℝ => ∫ z,D (forceCandidateClock i t z) ∂μ)=
      fun t => ∫ z : World n Unit×ℝ,|y (z.1.1 i)-y z.2| * π.candidateDurationDifference i t z ∂μ := by
    funext t
    simp_rw [hDForce]
  have hMP := P.forceCandidateClock_measurePreserving (Measure.dirac ()) i
  have hEInt := (hMP.integrable_comp_of_integrable hEI).integral_prod_right
  have hDInt := (hMP.integrable_comp_of_integrable hDI).integral_prod_right
  change Integrable (fun t : ℝ => ∫ z,E (forceCandidateClock i t z) ∂μ) Instance.uniformClock at hEInt
  change Integrable (fun t : ℝ => ∫ z,D (forceCandidateClock i t z) ∂μ) Instance.uniformClock at hDInt
  rw [hEAvg] at hEInt
  rw [hDAvg] at hDInt
  have hCompare := integral_mono_ae (hEInt.const_mul κ) hDInt
    (show ∀ᵐ t ∂Instance.uniformClock,
      κ*(if t<1-s then (∫ z,π.candidateDisagreementWeight i y t z ∂μ) else 0)≤
        ∫ z : World n Unit×ℝ,|y (z.1.1 i)-y z.2| * π.candidateDurationDifference i t z ∂μ by
      filter_upwards [show ∀ᵐ t ∂Instance.uniformClock,t∈Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc] with t ht
      by_cases hte : t<1-s
      · rw [if_pos hte]
        exact hFixed t ht.1 hte.le
      · rw [if_neg hte,mul_zero]
        exact integral_nonneg fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [integral_const_mul,← hEAvg,← hDAvg,
    ← P.integral_eq_candidate_clock_integral (Measure.dirac ()) i E hEM hEI,
    ← P.integral_eq_candidate_clock_integral (Measure.dirac ()) i D hDM hDI] at hCompare
  change κ*(∫ z,E z ∂μ)≤∫ z,D z ∂μ at hCompare
  have hmult := mul_le_mul_of_nonneg_left hLateBound hκ
  change κ*((∫ z,A z ∂μ)-2*s*(∫ a,y a ∂P.law i))≤∫ z,D z ∂μ
  have hSumκ := congrArg (fun a => κ*a) hSum
  nlinarith only [hSumκ,hCompare,hmult]

end ProphetSecretary.Model
