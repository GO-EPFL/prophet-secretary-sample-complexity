import ProphetSecretary.LowerBound.DurationBayesReduction
import ProphetSecretary.LowerBound.DurationBayesUpper

/-!
# The finite duration-response lower-bound criterion

The centered product scores and the positive fixed-optimizer duration
response are the hypotheses of `thm:bayes`. The proof derives the actual
two-law training estimate before applying the universal reward-to-scalar
comparison. No limiting policy or asymptotic score transfer is used.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace ProphetSecretary.LowerBound
open ProphetSecretary.Model ProphetSecretary.Probability

/-- Paper label `thm:bayes`. Normalized scalar gaps equal the base
optimizer's excess, and the fixed-policy duration score equals `B'(0)`.
Constants are chosen before accuracy, budget and the learner family. -/
theorem finite_duration_bayes_lower_bound
    (sizes : ℕ → ℕ) (P : ∀ j,Instance (sizes j)) {H I α b : ℝ}
    (hH : 0≤H) (hα : 0<α) (hb0 : 0<b)
    (hCap : ∀ j i,∀ᵐ x ∂(P j).law i,x≤H)
    (g : ∀ j,Fin (sizes j) → ℝ → ℝ) (hg : ∀ j i,Measurable (g j i))
    (hgb : ∀ j i x,|g j i x|≤1) (hgm : ∀ j i,(∫ x,g j i x ∂(P j).law i)=0)
    (w : ℕ → ℝ) (hw : ∀ j,w j∈Icc α (1-α))
    (hInfo : ∀ j,information (P j).law (g j)≤I)
    (πopt : ∀ j,RandomizedPolicy (sizes j))
    (hOpt : ∀ j,(πopt j).scalarObjective (P j) (w j) (1-w j)=optimalScalarValue (P j) (w j) (1-w j))
    (hCritical : Tendsto (fun j => normalizedScalarGap (P j) (w j)) atTop (𝓝 (0:ℝ)))
    (hResponse : ∀ j,b≤(πopt j).expectedDurationScore (P j) (g j)) :
    ∃ a ε0 : ℝ,0<a ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      ∀ k : ℕ,FeasibleBudget ε k → a/ε≤(k:ℝ) := by
  let hba : ∀ j i,∀ᵐ x ∂(P j).law i,|g j i x|≤1 := fun j i => Filter.Eventually.of_forall (hgb j i)
  let E := likelihoodExperiment sizes P g hg hba hgm w
  have hI : 0≤I := (information_nonnegative (P 0).law (g 0)).trans (hInfo 0)
  let v := α/2
  let A0 := (2*H+1)*Real.sqrt I
  let KB := 8/α
  let D := Real.sqrt I*Real.sqrt (Real.sqrt KB)
  let Ktest := 2*(A0^2+v^2*KB)
  let A := Ktest*I
  let B := (v*D)^(4/3:ℝ)
  let C := 4*(H+1)*I+v*(2*I)+1/2
  have hv : 0<v := by dsimp only [v]; positivity
  have hvα : v<α := by dsimp only [v]; linarith only [hα]
  have hA : 0≤A := by dsimp only [A,Ktest,KB]; positivity
  have hB : 0≤B := by dsimp only [B]; positivity
  have hC : 0≤C := by dsimp only [C]; positivity
  have hZero (j : ℕ) : E.law j 0=P j := likelihoodExperiment_law_zero sizes P g hg hba hgm w j
  have hCapE : ∀ j θ,|θ|≤1/4 → ∀ i,∀ᵐ x ∂(E.law j θ).law i,x≤H := by
    intro j θ _
    exact (P j).likelihoodWidePath_bounded (g j) (hg j) (hba j) (hgm j) θ (hCap j)
  have hGapEq : (fun j => E.baseWeightGap j (πopt j) 0)=(fun j => normalizedScalarGap (P j) (w j)) := by
    funext j
    unfold Experiment.baseWeightGap Experiment.targetGap
    rw [hZero j]
    change (πopt j).scalarObjective (P j) (w j) (1-w j)-
      optimalCompetitiveRatio*(w j*(P j).expectedMaximum+1-w j)=_
    rw [hOpt j]
    unfold normalizedScalarGap scalarGap
    ring
  have hCriticalE : Tendsto (fun j => E.baseWeightGap j (πopt j) 0) atTop (𝓝 (0:ℝ)) := by
    rw [hGapEq]
    exact hCritical
  have hDerivative (j : ℕ) : b≤deriv (E.durationExcess j (πopt j)) 0 := by
    rw [likelihoodExperiment_durationExcess_deriv sizes P hH hCap g hg hba hgm w j (πopt j)]
    exact hResponse j
  apply E.duration_bayes_reduction πopt hα hH hv hvα hb0 hA hB hC hw hCapE hCriticalE
  intro j k L t ht htQuarter
  have h := likelihoodExperiment_duration_binary_with_regret sizes P hH hI hα hCap g hg hgb hgm w hw hInfo
    j L (πopt j) (hOpt j) hv.le ht.le htQuarter (hDerivative j)
  have hr : 0 ≤ ∫ d, E.scalarRegret j (L.frozenRandomizedPolicy d.1 d.2)
      ∂binaryMixture (((E.law j t).reservoirLaw k).prod L.seedLaw)
        (((E.law j (-t)).reservoirLaw k).prod L.seedLaw) := by
    apply integral_nonneg
    intro d
    have hw01 : E.weight j ∈ Icc (0 : ℝ) 1 :=
      ⟨hα.le.trans (hw j).1, by change w j ≤ 1; linarith only [(hw j).2, hα]⟩
    exact (E.scalarRegret_mem_interval j _ hH (hCapE j 0 (by norm_num)) hw01).1
  dsimp only at h
  have h' := le_add_of_nonneg_right (a := (E.trainedDurationShiftedExcess j L t v+E.trainedDurationShiftedExcess j L (-t) (-v))/2)
    (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 4))
  refine h'.trans (h.trans_eq ?_)
  dsimp only [A,B,C,Ktest,A0,KB,D,E]
  ring

end ProphetSecretary.LowerBound
