import ProphetSecretary.Statistics.DiscreteFairGlobalUpper
import ProphetSecretary.Statistics.SharedPilotFairMarkLoss

/-! # Global sample guarantee with finite-bit outer marks -/

open MeasureTheory
open scoped Classical
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model

noncomputable def threeBlockFiniteBitLearner (n m : ℕ) : Learner n (sampleBudget m) :=
  if hm : 1≤m then publicFairMarkLearner hm (boundedFairLearner n m)
  else Learner.noTraining (firstPositivePolicy n)

lemma threeBlockFiniteBitLearner_hardBudget (n m : ℕ)
    (s : (threeBlockFiniteBitLearner n m).Seed) (y : Reservoir n (sampleBudget m)) (i : Fin n) :
    requests (trainingTranscript (threeBlockFiniteBitLearner n m).request s y) i≤3*m := by
  simpa only [sampleBudget_eq] using (threeBlockFiniteBitLearner n m).hard_budget s y i

/-- The finite-bit marks preserve the global sharp sample order even for
unbounded offers with finite expected maximum. -/
theorem exists_threeBlockFiniteBitLearner_rate :
    ∃ D : ℝ,0<D ∧ ∃ m₀ : ℕ,2≤m₀ ∧ ∀ (n m : ℕ),0<n → m₀≤m →
      ∀ P : Instance n,Integrable Instance.maximum P.valuesLaw →
      (optimalCompetitiveRatio-D/(m:ℝ))*P.expectedMaximum≤
        (threeBlockFiniteBitLearner n m).expectedReward P := by
  obtain ⟨D,hD,m₀,hm₀,hRate⟩ := exists_threeBlockFairLearner_rate
  refine ⟨D+1,by linarith only [hD],m₀,hm₀,?_⟩
  intro n m hn hm P hP
  have hm1 : 1≤m := by omega
  have hmR : (0:ℝ)<m := Nat.cast_pos.mpr (by omega)
  have hmR1 : (1:ℝ)≤m := by exact_mod_cast hm1
  have hRateP := hRate n m hn hm P hP
  have hMark := publicFairMarkLearner_reward_loss hn hm1 (boundedFairLearner n m) P hP
  have hLoss : P.expectedMaximum/(2*(m:ℝ)^2)≤P.expectedMaximum/(m:ℝ) :=
    div_le_div_of_nonneg_left P.expectedMaximum_nonnegative hmR (by nlinarith only [hmR1,sq_nonneg ((m:ℝ)-1)])
  have hAlgebra : (optimalCompetitiveRatio-(D+1)/(m:ℝ))*P.expectedMaximum=
      (optimalCompetitiveRatio-D/(m:ℝ))*P.expectedMaximum-P.expectedMaximum/(m:ℝ) := by ring
  rw [threeBlockFairLearner,dif_pos hm1] at hRateP
  rw [threeBlockFiniteBitLearner,dif_pos hm1,hAlgebra]
  linarith only [hRateP,hMark,hLoss]

/-- A natural constant can be fixed before epsilon, the size and the laws. -/
theorem finiteBit_epsilon_learner_upper :
    ∃ A : ℕ,2≤A ∧ ∀ ε : ℝ,ε∈Set.Ioo (0:ℝ) 1 →
      let m := Nat.ceil ((A:ℝ)/ε)
      (∀ n,(threeBlockFiniteBitLearner n m).Guarantees (optimalCompetitiveRatio-ε)) ∧
        (sampleBudget m:ℝ)≤(3*((A:ℝ)+1))/ε := by
  obtain ⟨D,hD,m₀,hm₀,hRate⟩ := exists_threeBlockFiniteBitLearner_rate
  let A := m₀+Nat.ceil D+1
  have hA0 : 0<A := by unfold A; omega
  have hAm₀ : m₀≤A := by unfold A; omega
  have hDA : D≤(A:ℝ) := (Nat.le_ceil D).trans (Nat.cast_le.mpr (show Nat.ceil D≤A by unfold A; omega))
  have hA2 : 2≤A := by unfold A; omega
  refine ⟨A,hA2,?_⟩
  intro ε hε
  dsimp only
  let m := Nat.ceil ((A:ℝ)/ε)
  have hA : (0:ℝ)<A := Nat.cast_pos.mpr hA0
  have hQuot : (A:ℝ)/ε≤(m:ℝ) := Nat.le_ceil _
  have hAm : (A:ℝ)≤m := by
    have hProd : (A:ℝ)*ε≤A := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε.2.le hA.le
    exact ((le_div_iff₀ hε.1).mpr hProd).trans hQuot
  have hmA : A≤m := Nat.cast_le.mp hAm
  have hm₀m : m₀≤m := hAm₀.trans hmA
  have hmR : (0:ℝ)<m := Nat.cast_pos.mpr (by omega)
  have hTolerance : D/(m:ℝ)≤ε := by
    apply (div_le_iff₀ hmR).mpr
    have h := (div_le_iff₀ hε.1).mp hQuot
    exact hDA.trans (by simpa only [mul_comm] using h)
  constructor
  · intro n P hP
    have h := hRate n m (P.size_pos_of_expectedMaximum_pos hP.2) hm₀m P hP.1
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hTolerance _) P.expectedMaximum_nonnegative).trans h
  · have hCeil : (m:ℝ)≤(A:ℝ)/ε+1 := (Nat.ceil_lt_add_one (div_nonneg hA.le hε.1.le)).le
    have hScale := mul_le_mul_of_nonneg_right hCeil hε.1.le
    rw [add_mul,div_mul_cancel₀ _ hε.1.ne',one_mul] at hScale
    have hBudget : (sampleBudget m:ℝ)=3*(m:ℝ) := by rw [sampleBudget_eq]; push_cast; rfl
    rw [hBudget]
    apply (le_div_iff₀ hε.1).mpr
    nlinarith only [hScale,hε.2.le]

/-- The same concrete learner supplies a feasible hard sample budget. -/
theorem finiteBit_epsilon_sample_upper :
    ∃ A : ℕ,0<A ∧ ∀ ε : ℝ,ε∈Set.Ioo (0:ℝ) 1 →
      let m := Nat.ceil ((A:ℝ)/ε)
      FeasibleBudget ε (sampleBudget m) ∧ (sampleBudget m:ℝ)≤(3*((A:ℝ)+1))/ε := by
  obtain ⟨A,hA,hUpper⟩ := finiteBit_epsilon_learner_upper
  refine ⟨A,by omega,?_⟩
  intro ε hε
  exact ⟨⟨fun n => threeBlockFiniteBitLearner n _,(hUpper ε hε).1⟩,(hUpper ε hε).2⟩

end ProphetSecretary.Statistics.SharedPilot
