import ProphetSecretary.LowerBound.FiniteDurationBayes
import ProphetSecretary.Probability.BoundedScoreRepresentative

/-!
# The finite lower criterion with almost-sure score bounds

Scores need be bounded only under their marginal laws. Globally bounded
measurable representatives preserve the information, centered means,
product tilts and fixed-optimizer duration response.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace ProphetSecretary.LowerBound
open ProphetSecretary.Model ProphetSecretary.Probability

/-- The almost-sure form of `thm:bayes`, without restrictions on score
values outside the support of the original offer distributions. -/
theorem finite_duration_bayes_lower_bound_ae
    (sizes : ℕ → ℕ) (P : ∀ j,Instance (sizes j)) {H I α b : ℝ}
    (hH : 0≤H) (hα : 0<α) (hb0 : 0<b)
    (hCap : ∀ j i,∀ᵐ x ∂(P j).law i,x≤H)
    (g : ∀ j,Fin (sizes j) → ℝ → ℝ) (hg : ∀ j i,Measurable (g j i))
    (hgb : ∀ j i,∀ᵐ x ∂(P j).law i,|g j i x|≤1)
    (hgm : ∀ j i,(∫ x,g j i x ∂(P j).law i)=0)
    (w : ℕ → ℝ) (hw : ∀ j,w j∈Icc α (1-α))
    (hInfo : ∀ j,information (P j).law (g j)≤I)
    (πopt : ∀ j,RandomizedPolicy (sizes j))
    (hOpt : ∀ j,(πopt j).scalarObjective (P j) (w j) (1-w j)=optimalScalarValue (P j) (w j) (1-w j))
    (hCritical : Tendsto (fun j => normalizedScalarGap (P j) (w j)) atTop (𝓝 (0:ℝ)))
    (hResponse : ∀ j,b≤(πopt j).expectedDurationScore (P j) (g j)) :
    ∃ a ε0 : ℝ,0<a ∧ 0<ε0 ∧ ∀ ε,ε∈Ioo (0:ℝ) ε0 →
      ∀ k : ℕ,FeasibleBudget ε k → a/ε≤(k:ℝ) := by
  let r : ∀ j,Fin (sizes j) → ℝ → ℝ := fun j i => boundedScoreRepresentative (g j i)
  have hr (j : ℕ) (i : Fin (sizes j)) : Measurable (r j i) := measurable_boundedScoreRepresentative (hg j i)
  have hBound (j : ℕ) (i : Fin (sizes j)) (x : ℝ) : |r j i x|≤1 := boundedScoreRepresentative_abs_le_one _ _
  have hEq (j : ℕ) (i : Fin (sizes j)) : r j i=ᵐ[(P j).law i]g j i := boundedScoreRepresentative_eq_ae _ _ (hgb j i)
  have hMean (j : ℕ) (i : Fin (sizes j)) : (∫ x,r j i x ∂(P j).law i)=0 :=
    (integral_congr_ae (hEq j i)).trans (hgm j i)
  have hInf (j : ℕ) : information (P j).law (r j)≤I := by
    rw [information_congr_ae (P j).law (r j) (g j) (hEq j)]
    exact hInfo j
  have hResp (j : ℕ) : b≤(πopt j).expectedDurationScore (P j) (r j) := by
    rw [(πopt j).expectedDurationScore_congr_ae (P j) (r j) (g j) (hEq j)]
    exact hResponse j
  exact finite_duration_bayes_lower_bound sizes P hH hα hb0 hCap r hr hBound hMean w hw hInf πopt hOpt hCritical hResp

end ProphetSecretary.LowerBound
