import ProphetSecretary.FixedHorizon.LinearProgram
import ProphetSecretary.FixedHorizon.ProgramChoice
import ProphetSecretary.FixedHorizon.PaddedRealization

/-! # The fixed-horizon program in both accuracy regimes

If nε ≤ 1 we use the positive-margin program. A constant number of
extra zero identities handles all short horizons with the same code.
Otherwise a bounded scan finds the uniform program's sample budget.
-/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 1024

def LinearRun (n N m : ℕ) (α s M p b : ℝ) (C k : ℕ) (ε : ℝ) : Prop :=
  ∃ (hn : 0 < n+N) (hm : 2 ≤ m),
    letI : NeZero (n+N) := ⟨hn.ne'⟩
    letI : NeZero m := ⟨by omega⟩
    let hJ := Nat.mul_pos (show 0 < m by omega) hn
    let L := Runtime.full (n+N) m (m*(n+N)) leftEnd (α/root (n+N)) s
      (8*M*root (n+N)) p (b/((n+N:ℕ):ℝ)) hJ
    (Runtime.rank (L.removeZeros (n:=n) (N:=N))).Guarantees (optimalCompetitiveRatio-ε) ∧
      feasible n ε (3*m) ∧
      Padded.Realization n N m leftEnd α s M p b C k hm hJ

lemma every_linear_run :
    ∃ (A N : ℕ) (α s M p b : ℝ) (C k : ℕ), 0 < A ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < n → 0 ≤ ε →
        LinearRun n N (A*(n+N)) α s M p b C k ε := by
  obtain ⟨A,α,s,M,p,b,a,hA,ha,h⟩ := linear_algorithm
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,k,hwork⟩ := Padded.realization ⟨left_range.1,left_range.2.le⟩ α s M p b
  refine ⟨A,N,α,s,M,p,b,C,k,hA,?_⟩
  intro n ε hn hε
  have hn' : 0 < n+N := by omega
  have hm' := Nat.mul_pos hA hn'
  letI : NeZero (n+N) := ⟨hn'.ne'⟩
  letI : NeZero (A*(n+N)) := ⟨hm'.ne'⟩
  have hJ := Nat.mul_pos hm' hn'
  obtain ⟨hm,hs,hguar,hfeas⟩ := hN (n+N) (by omega) hJ
  refine ⟨hn',hm,?_,?_,hwork n N _ hm hJ hs⟩
  · have hbound := Padded.guarantees (n:=n) (N:=N) _ hguar
    intro P hP
    have hge : 0 ≤ a/((n+N:ℕ):ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right (by linarith only [hge,hε] :
      optimalCompetitiveRatio-ε ≤ optimalCompetitiveRatio+a/((n+N:ℕ):ℝ)) hP.2.le).trans
        (hbound P hP)
  · exact feasible_mono_error (feasible_of_le_horizon (Nat.le_add_right n N) hfeas)
      ((neg_nonpos.mpr (by positivity)).trans hε)

/-- The actual two branches. Their resource bounds include the public
budget selection. Both sample and work bounds hold before any input law
or training outcome is chosen. -/
theorem fixed_horizon_program :
    ∃ (A N R m₀ : ℕ) (α s M p b D B : ℝ) (C k U j W q : ℕ), 0 < B ∧
      ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → ε ∈ Icc (0:ℝ) 1 →
        let m := chosenBlock A N R m₀ D n ε
        let work := searchWork R m₀ D n ε
        3*(m:ℝ) ≤ B*rate n ε ∧ feasible n ε (3*m) ∧
        (if (n:ℝ)*ε ≤ 1 then
           LinearRun n N m α s M p b C k ε ∧ work+C*(n+N+m+2)^k ≤ W*(n+2)^q
         else
           UniformProgram n m U j ε ∧ work+U*(n+m+2)^j ≤ W*(n+2)^q) := by
  obtain ⟨A,N,α,s,M,p,b,C,k,_,hlin⟩ := every_linear_run
  obtain ⟨R,m₀,U,j,D,B,W,q,hB,h⟩ := program_choice A N C k
  refine ⟨A,N,R,m₀,α,s,M,p,b,D,B,C,k,U,j,W,q,hB,?_⟩
  intro n ε hn hε
  have hn' : 0 < n := by omega
  have hi := h n ε hn' hε
  refine ⟨hi.1,?_⟩
  have hj := hi.2
  by_cases htest : (n:ℝ)*ε ≤ 1
  · rw [if_pos htest] at hj
    have hreal := hlin n ε hn' hε.1
    have hreal' : LinearRun n N (chosenBlock A N R m₀ D n ε) α s M p b C k ε := by
      rw [hj.1]
      exact hreal
    refine ⟨?_,by rw [if_pos htest]; exact ⟨hreal',hj.2⟩⟩
    obtain ⟨_,_,_,hf,_⟩ := hreal'
    exact hf
  · rw [if_neg htest] at hj
    refine ⟨?_,by rw [if_neg htest]; exact hj⟩
    obtain ⟨_,_,_,hf,_⟩ := hj.1
    exact hf

end
end ProphetSecretary.FixedHorizon
