import ProphetSecretary.Statistics.SharedPilotBudget
import ProphetSecretary.Model.CompetitiveBasic
import ProphetSecretary.FixedHorizon.TargetValue
import ProphetSecretary.FixedHorizon.Budget

/-! # Lifting a positive margin through the shared pilot -/

open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.SharedPilot

variable {n m : ℕ}

def BoundedMargin (L : Learner n (2*m)) (a : ℝ) : Prop :=
  ∀ Q : Instance n, (1/65536 ≤ Q.expectedMaximum ∧ Q.expectedMaximum ≤ 1/64) →
    Q.positiveCount ≤ 2*Real.log (m:ℝ) → (∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) →
    (∀ᵐ ω : (L.randomizedPolicy Q).World ∂Q.worldLaw (L.randomizedPolicy Q).seedLaw,
      L.policy.AcceptsReachedCap 1 ω.2.2 ω.1 ω.2.1) ∧
    optimalCompetitiveRatio*Q.expectedMaximum+a ≤ L.expectedReward Q ∧
    ∀ i, optimalCompetitiveRatio+a ≤ L.reachProbability Q i

theorem pilot_margin (hn : 0 < n) (hm : 268435456 ≤ m) (L : Learner n (2*m))
    {a : ℝ} (ha : 0 ≤ a) (hsmall : a ≤ 1/8) (hmargin : BoundedMargin L a) :
    (learner (by omega) L).Guarantees (optimalCompetitiveRatio + a - 3/(m:ℝ)) := by
  let C := optimalCompetitiveRatio+a
  have hC : 0 ≤ C := add_nonneg optimalCompetitiveRatio_nonnegative ha
  have hhi : C ≤ 127/128 := by
    unfold C
    linarith only [optimalCompetitiveRatio_le_threeQuarters,hsmall]
  have hbase : 0 ≤ C - 65536*0/(m:ℝ) := by simpa using hC
  intro P hP
  have h := reduction_of_bounded_guarantees hn hm L (K:=0) le_rfl hC hhi hbase
    (fun Q hM hcount hc => by
      obtain ⟨hacc,hr,hq⟩ := hmargin Q hM hcount hc
      refine ⟨hacc,?_,fun i => ?_⟩
      · unfold C
        linarith only [hr,mul_le_of_le_one_right ha (by linarith only [hM.2] : Q.expectedMaximum ≤ 1),
          show (0:ℝ)/m=0 by simp]
      · simpa only [C,zero_div,sub_zero] using hq i) P hP.1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hP.2.le) h
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (by linarith only [hhi]) (Nat.cast_nonneg m)) C

theorem lift_fixed_budget (hn : 0 < n) (hm : 268435456 ≤ m) (L : Learner n (2*m))
    {a : ℝ} (ha : 0 < a) (hsmall : a/n ≤ 1/8) (hsize : 6*(n:ℝ) ≤ a*m)
    (hmargin : BoundedMargin L (a/n)) :
    (learner (by omega) L).Guarantees (optimalCompetitiveRatio+a/(2*n)) ∧
      feasible n (-(a/(2*n))) (3*m) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hcost : 3/(m:ℝ) ≤ a/(2*n) := (div_le_div_iff₀ hm' (by positivity)).mpr
    (by linarith only [hsize])
  have h' : (learner (by omega) L).Guarantees (optimalCompetitiveRatio+a/(2*n)) := by
    intro P hP
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hP.2.le)
      (pilot_margin hn hm L (by positivity) hsmall hmargin P hP)
    linarith only [hcost,show a/(n:ℝ) = 2*(a/(2*n)) by ring]
  refine ⟨h',?_⟩
  rw [← sampleBudget_eq]
  exact ⟨learner (by omega) L,by rw [sub_neg_eq_add]; exact h'⟩

end ProphetSecretary.FixedHorizon
