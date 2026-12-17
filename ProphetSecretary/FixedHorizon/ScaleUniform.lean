import ProphetSecretary.FixedHorizon.HorizonOrder
import ProphetSecretary.Statistics.RealSharedPilotGuarantee
import ProphetSecretary.Model.RankLearnerToClock

/-! # The uniform learner when the accuracy budget is smaller

Use a bounded comparison scan to find the first block length for which
the uniform guarantee suffices. A public multiple of the horizon bounds the scan.
-/

open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Statistics.Calibration.RealSharedPilotRuntime

noncomputable section

set_option maxRecDepth 4000
set_option synthInstance.maxSize 512

/-- The original rank program, its actual input law, the hard sample
bound and every-outcome resource bound, at a specified pair of sizes. -/
def UniformProgram (n m C k : ℕ) (ε : ℝ) : Prop :=
  ∃ (hn : 0 < n) (hm : 2 ≤ m),
  let x : DiscreteExecutionParameters := ⟨n,m,0,hn,hm⟩
  (learner x).Guarantees (optimalCompetitiveRatio - ε) ∧ feasible n ε (3*m) ∧
    (∀ P : Instance n, Integrable Instance.maximum P.valuesLaw →
      (optimalCompetitiveRatio - ε)*P.expectedMaximum ≤
        ∫ w, oracleReward x w ∂oracleWorldLaw x P) ∧
    (∀ (y : Reservoir n (SharedPilot.sampleBudget m)) (s : (learner x).Seed) (i : Fin n),
      requests (trainingTranscript (learner x).request s y) i ≤ 3*m) ∧
    (∀ (y : Reservoir n (SharedPilot.sampleBudget m)) (bits : Bits x)
      (rank identity : Fin n → Fin n) (v : Fin n → ℝ) (H : Fin n → RankHistory n),
      let a := prepare x y bits
      a.work+(∑ j, (decision x a (rank j) (identity j) (v j) (H j)).2)+fairReads x bits ≤
        C*(n+m+2)^k)

lemma uniform_program_of_rate {D ε : ℝ} {n m C k : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hε : D/(m:ℝ) ≤ ε)
    (hstat : ∀ P : Instance n, Integrable Instance.maximum P.valuesLaw →
      (optimalCompetitiveRatio-D/(m:ℝ))*P.expectedMaximum ≤
        ∫ w, oracleReward ⟨n,m,0,hn,hm⟩ w ∂oracleWorldLaw ⟨n,m,0,hn,hm⟩ P)
    (hwork : ∀ (x : DiscreteExecutionParameters)
      (y : Reservoir x.n (SharedPilot.sampleBudget x.m)) (bits : Bits x)
      (rank identity : Fin x.n → Fin x.n) (v : Fin x.n → ℝ) (H : Fin x.n → RankHistory x.n),
      let a := prepare x y bits
      a.work+(∑ j, (decision x a (rank j) (identity j) (v j) (H j)).2)+fairReads x bits ≤
        C*(x.n+x.m+2)^k) :
    UniformProgram n m C k ε := by
  let x : DiscreteExecutionParameters := ⟨n,m,0,hn,hm⟩
  have hu (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw) :
      (optimalCompetitiveRatio-ε)*P.expectedMaximum ≤ ∫ w, oracleReward x w ∂oracleWorldLaw x P :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hε _) P.expectedMaximum_nonnegative).trans
      (hstat P hP)
  have hr : (learner x).Guarantees (optimalCompetitiveRatio - ε) := by
    intro P hP
    rw [←oracleReward_integral]
    exact hu P hP.1
  refine ⟨hn,hm,hr,?_,hu,learner_hardBudget x,hwork x⟩
  rw [←SharedPilot.sampleBudget_eq]
  exact ⟨(learner x).rankToClock, ((learner x).rankToClock_guarantees_iff _).mpr hr⟩

def uniformScan (m₀ r : ℕ) (D ε : ℝ) : ℕ × ℕ :=
  let q := countedKnotScan (fun j => (j:ℝ)*ε) D 0 r
  (max m₀ q.1,q.2+1)

lemma uniformScan_work (m₀ r : ℕ) (D ε : ℝ) :
    (uniformScan m₀ r D ε).2 ≤ 4*r+2 :=
  Nat.add_le_add_right (countedKnotScan_work _ _ _ _) 1

lemma uniformScan_bounds {m₀ r : ℕ} {D ε : ℝ} (hD : 0 < D) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hr : m₀ ≤ r) (ht : D ≤ (r:ℝ)*ε) :
    let q := uniformScan m₀ r D ε
    m₀ ≤ q.1 ∧ q.1 ≤ r ∧ 3*(q.1:ℝ) ≤ 3*((m₀:ℝ)+D+1)/ε ∧
      q.2 ≤ 4*r+2 ∧ D/(q.1:ℝ) ≤ ε := by
  let v := fun j : ℕ => (j:ℝ)*ε
  let j := calibrationCrossing v D r
  obtain ⟨hj,hjr,hprev,hnow⟩ := calibrationCrossing_bounds v D r (by simpa [v]) ht
  change 1 ≤ j at hj
  change j ≤ r at hjr
  change ((j-1 : ℕ):ℝ)*ε < D at hprev
  change D ≤ (j:ℝ)*ε at hnow
  rw [Nat.cast_sub hj,Nat.cast_one] at hprev
  let q := uniformScan m₀ r D ε
  have he : q.1 = max m₀ j := by
    unfold q uniformScan
    simp only [countedKnotScan_value,zero_add]
    rfl
  have h₀ : m₀ ≤ q.1 := he.symm ▸ le_max_left _ _
  have h₁ : j ≤ q.1 := he.symm ▸ le_max_right _ _
  have hpos : 0 < (q.1:ℝ) := Nat.cast_pos.mpr (hj.trans h₁)
  refine ⟨h₀,le_trans he.le (max_le hr hjr),?_,uniformScan_work _ _ _ _,?_⟩
  · apply (le_div_iff₀ hε.1).mpr
    have hb : (q.1:ℝ) ≤ m₀ + (j:ℝ) := by
      exact_mod_cast (show q.1 ≤ m₀+j from he.le.trans (by omega))
    linarith only [mul_le_mul_of_nonneg_right hb hε.1.le,
      mul_le_mul_of_nonneg_left hε.2 (Nat.cast_nonneg m₀),hε.2,hprev]
  · apply (div_le_iff₀ hpos).mpr
    exact hnow.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) hε.1.le).trans_eq
      (mul_comm _ _))

theorem uniform_program :
    ∃ B D : ℝ, ∃ m₀ C k : ℕ, 0 < D ∧ 0 < B ∧ 2 ≤ m₀ ∧
      (∀ n m : ℕ, 0 < n → m₀ ≤ m → UniformProgram n m C k (D/m)) ∧
      (∀ (n r : ℕ) (ε : ℝ), 0 < n → ε ∈ Ioc (0:ℝ) 1 → m₀ ≤ r → D ≤ (r:ℝ)*ε →
        let q := uniformScan m₀ r D ε
        m₀ ≤ q.1 ∧ q.1 ≤ r ∧ 3*(q.1:ℝ) ≤ B/ε ∧ q.2 ≤ 4*r+2 ∧ UniformProgram n q.1 C k ε) := by
  obtain ⟨D,hD,m₀,hm₀,hstat⟩ := oracle_reward_rate
  obtain ⟨C,k,hwork⟩ := polynomial_hard_resources
  refine ⟨3*((m₀:ℝ)+D+1),D,m₀,C,k,hD,by positivity,hm₀,?_,?_⟩
  · intro n m hn hm
    exact uniform_program_of_rate hn (hm₀.trans hm) le_rfl
      (hstat ⟨n,m,0,hn,hm₀.trans hm⟩ hm) hwork
  · intro n r ε hn hε hr ht
    obtain ⟨h1,h2,h3,h4,h5⟩ := uniformScan_bounds hD hε hr ht
    exact ⟨h1,h2,h3,h4,uniform_program_of_rate hn (hm₀.trans h1) h5
      (hstat ⟨n,_,0,hn,hm₀.trans h1⟩ h1) hwork⟩

end

end ProphetSecretary.FixedHorizon
