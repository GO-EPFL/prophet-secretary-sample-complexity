import ProphetSecretary.Statistics.ScalarKeyRecursion
import ProphetSecretary.Statistics.IndependentKeyKernel

/-! # The scalar value is the independent-key fixed point -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Model

variable {n : ℕ} {k : Fin n → ℕ} [∀ i, NeZero (k i)]

lemma scalarPlannerReferenceIntegrand_abs_le (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1)
    (x : ScalarPlannerState n) (o : PlannerUniformOutput n) :
    |scalarPlannerReferenceIntegrand y hy x o|≤1 := by
  cases h : o.1 with
  | none => simp [scalarPlannerReferenceIntegrand,h]
  | some i =>
    simpa only [scalarPlannerReferenceIntegrand,scalarPlannerTime,h] using
      weightedContinuationIntegrand_abs_le_one y hy hcap (plannerUnit_mem x.2.1).1
        (scalarPlannerDurationWeight_mem x).1 (i,o.2)

lemma scalarKeyNormalizedValue_fixed (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (x : ScalarPlannerState n)
    (hx : (scalarKeyRecursion y).isEmpty x=false) :
    scalarPlannerNormalizedValue y hy x=(scalarKeyRecursion y).offset x+
      (1/4)*∫ seed, (let o := (scalarKeyRecursion y).sample x seed
        (scalarKeyRecursion y).payoff x o
          (scalarPlannerNormalizedValue y hy ((scalarKeyRecursion y).child x o)))
        ∂independentKeySeedLaw n := by
  let A := plannerActive y x.1
  let p := plannerPositiveProbability y
  let F := scalarPlannerReferenceIntegrand y hy x
  have hA : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_false hx)
  have hp : ∀ i∈A,0<p i := fun i hi => plannerActive_positive y x.1 hi
  have hI : (∫ seed, (let o := (scalarKeyRecursion y).sample x seed
      (scalarKeyRecursion y).payoff x o
        (scalarPlannerNormalizedValue y hy ((scalarKeyRecursion y).child x o)))
        ∂independentKeySeedLaw n)=
      (4*plannerContraction A p)*∫ o, weightedContinuationIntegrand y hy (scalarPlannerTime x)
        (scalarPlannerDurationWeight x) o ∂plannerKernelLaw A p := by
    calc
      _ = ∫ seed, F (independentKeyTransition A p seed.1 seed.2)
          ∂(Instance.clocksLaw n).prod (Instance.clocksLaw n) :=
        integral_congr_ae (ae_of_all _ (fun seed => scalarKeyPayoff_at_normalizedChild y hy hcap x
          ((scalarKeyRecursion y).sample x seed)))
      _ = _ := integral_independentKeyTransition A p hA hp F
        (measurable_scalarPlannerReferenceIntegrand y hy x)
        (scalarPlannerReferenceIntegrand_abs_le y hy hcap x) rfl
  rw [hI]
  have hB := empiricalPlanner_weightedBellman y hy hcap A hA hp
    (plannerUnit_mem x.2.1).1 (scalarPlannerDurationWeight_mem x).1
  change scalarPlannerNormalizedValue y hy x=(scalarKeyRecursion y).offset x+
    (1/4)*(4*plannerContraction A p*_)
  rw [show ∀ a b : ℝ, (1/4)*(4*a*b)=a*b by intros; ring]
  exact hB

end ProphetSecretary.Statistics
