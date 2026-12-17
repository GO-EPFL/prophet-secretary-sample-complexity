import ProphetSecretary.FixedHorizon.LinearAlgorithm
import ProphetSecretary.FixedHorizon.RuntimeRealization

/-! # The polynomial-time learner with a strict margin, at the linear budget -/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics

set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000

/-- The reward, sample count, decisions and work all refer to the same
rank learner. The real-arithmetic bound is pointwise in the input,
random draws and observation histories. -/
theorem linear_program :
    ∃ (A : ℕ) (α s M p b a : ℝ) (C k : ℕ), 0 < A ∧ 0 < a ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] [NeZero (A*n)] (hJ : 0 < A*n*n),
        ∃ hm : 2 ≤ A*n, b/(n:ℝ) ∈ Ico (0:ℝ) (1/2) ∧
        let m := A*n
        let L := Runtime.full n m (m*n) leftEnd (α/root n) s (8*M*root n) p (b/n) hJ
        L.Guarantees (optimalCompetitiveRatio+a/n) ∧
        (∀ P : Instance n, P.HasPositiveFiniteMaximum →
          (optimalCompetitiveRatio+a/n)*P.expectedMaximum ≤ (Runtime.rank L).expectedReward P) ∧
        Runtime.Realization (n:=n) (m:=m) leftEnd α s M p b C k hm hJ ∧
        feasible n (-(a/n)) (3*m) := by
  obtain ⟨A,α,s,M,p,b,a,hA,ha,h⟩ := linear_algorithm
  obtain ⟨C,k,hwork⟩ := Runtime.realization ⟨left_range.1,left_range.2.le⟩ α s M p b
  refine ⟨A,α,s,M,p,b,a,C,k,hA,ha,?_⟩
  filter_upwards [h] with n hn
  intro _ _ hJ
  obtain ⟨hm,hs,hguar,hfeas⟩ := hn hJ
  have hr := hwork n (A*n) hm hJ hs
  refine ⟨hm,hs,hguar,?_,hr,hfeas⟩
  intro P hP
  rw [Runtime.rank_reward]
  exact hguar P hP

end ProphetSecretary.FixedHorizon
