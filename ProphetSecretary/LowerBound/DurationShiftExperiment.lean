import ProphetSecretary.LowerBound.LikelihoodExperimentData
import ProphetSecretary.Probability.FiniteExperimentTaylor

/-!
# Hidden shifts of the duration coefficient

The reward coefficient stays fixed. The evaluator changes only the
duration coefficient, while the learner observes the same training and
online law. The duration excess is `B` in `thm:bayes`; every derivative
below holds the competing policy fixed.
-/

open MeasureTheory Set
open scoped Topology
namespace ProphetSecretary.LowerBound
open ProphetSecretary.Model ProphetSecretary.Probability

noncomputable def Experiment.durationExcess (E : Experiment) (j : ℕ)
    (π : RandomizedPolicy (E.size j)) (θ : ℝ) : ℝ :=
  π.expectedDuration (E.law j θ)-optimalCompetitiveRatio

noncomputable def Experiment.durationShiftedExcess (E : Experiment) (j : ℕ)
    (π : RandomizedPolicy (E.size j)) (θ v : ℝ) : ℝ :=
  π.scalarObjective (E.law j θ) (E.weight j) (1-E.weight j-v)-
    optimalCompetitiveRatio*(E.weight j*(E.law j θ).expectedMaximum+1-E.weight j-v)

lemma Experiment.durationShiftedExcess_eq (E : Experiment) (j : ℕ)
    (π : RandomizedPolicy (E.size j)) (θ v : ℝ)
    (hP : Integrable Instance.maximum (E.law j θ).valuesLaw) :
    E.durationShiftedExcess j π θ v=E.baseWeightGap j π θ-v*E.durationExcess j π θ := by
  unfold durationShiftedExcess baseWeightGap targetGap durationExcess
  rw [π.scalarObjective_eq _ hP,π.scalarObjective_eq _ hP]
  ring

lemma Experiment.durationExcess_difference (E : Experiment) (j : ℕ)
    (π ρ : RandomizedPolicy (E.size j)) (θ : ℝ) :
    E.durationExcess j π θ-E.durationExcess j ρ θ=
      π.expectedDuration (E.law j θ)-ρ.expectedDuration (E.law j θ) := by
  unfold durationExcess
  ring

/-- The fixed-policy duration derivative is its actual complete score
expectation. There is no derivative of a reoptimized policy here. -/
theorem likelihoodExperiment_durationExcess_deriv (sizes : ℕ → ℕ) (P : ∀ j,Instance (sizes j))
    {H : ℝ} (hH : 0≤H) (hCap : ∀ j i,∀ᵐ x ∂(P j).law i,x≤H)
    (g : ∀ j,Fin (sizes j) → ℝ → ℝ) (hg : ∀ j i,Measurable (g j i))
    (hb : ∀ j i,∀ᵐ x ∂(P j).law i,|g j i x|≤1)
    (hm : ∀ j i,(∫ x,g j i x ∂(P j).law i)=0) (w : ℕ → ℝ)
    (j : ℕ) (π : RandomizedPolicy (sizes j)) :
    deriv ((likelihoodExperiment sizes P g hg hb hm w).durationExcess j π) 0=
      π.expectedDurationScore (P j) (g j) := by
  have hd := π.hasDerivAt_scalarObjective_likelihoodWidePath_zero (P j) (w := 0) (c := 1)
    hH (hCap j) (le_refl _) zero_le_one (g j) (hg j) (hb j) (hm j)
  have he := π.scalarLikelihoodDerivative_eq_scores (P j) hH (hCap j) (g j) (hg j) (hb j) 0 1
  simp only [zero_mul,one_mul,zero_add] at he
  rw [he] at hd
  have hFun : (fun t => π.scalarObjective ((P j).likelihoodWidePath (g j) (hg j) (hb j) (hm j) t) 0 1)=
      (fun t => π.expectedDuration ((P j).likelihoodWidePath (g j) (hg j) (hb j) (hm j) t)) := by
    funext t
    unfold RandomizedPolicy.scalarObjective RandomizedPolicy.expectedDuration
    simp only [zero_mul,one_mul,zero_add]
  rw [hFun] at hd
  exact (hd.sub_const optimalCompetitiveRatio).deriv

/-- The uniform Taylor remainder for `B` uses duration bounded by one.
It has no dependence on instance size or on the competing policy. -/
theorem likelihoodExperiment_durationExcess_taylor (sizes : ℕ → ℕ) (P : ∀ j,Instance (sizes j))
    {H I : ℝ} (hH : 0≤H) (hCap : ∀ j i,∀ᵐ x ∂(P j).law i,x≤H)
    (g : ∀ j,Fin (sizes j) → ℝ → ℝ) (hg : ∀ j i,Measurable (g j i))
    (hb : ∀ j i,∀ᵐ x ∂(P j).law i,|g j i x|≤1)
    (hm : ∀ j i,(∫ x,g j i x ∂(P j).law i)=0) (w : ℕ → ℝ)
    (hInfo : ∀ j,information (P j).law (g j)≤I)
    (j : ℕ) (π : RandomizedPolicy (sizes j)) {t : ℝ} (ht : |t|≤1/4) :
    let E := likelihoodExperiment sizes P g hg hb hm w
    |E.durationExcess j π t-E.durationExcess j π 0-t*deriv (E.durationExcess j π) 0|≤2*t^2*I := by
  have h := (finite_likelihood_payoff_taylor sizes P hH hCap g hg hb hm hInfo j π t ht).2.1
  dsimp only
  rw [likelihoodExperiment_durationExcess_deriv sizes P hH hCap g hg hb hm w j π]
  unfold Experiment.durationExcess
  rw [likelihoodExperiment_law_zero sizes P g hg hb hm w j]
  dsimp only [likelihoodExperiment] at h ⊢
  convert h using 1
  ring

end ProphetSecretary.LowerBound
