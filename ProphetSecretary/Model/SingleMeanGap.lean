import ProphetSecretary.Model.SingleIdentityAfter
import ProphetSecretary.Model.NumericalCompetitiveBound

/-!
# Separation of the maximum from every individual mean

Taking one prescribed identity in a terminal interval gives an explicit
reward-duration pair. At the interval length sqrt(3)-1 the two
coefficients coincide, giving the separation used by duration response.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma RandomizedPolicy.chooseIdentityAfter_expectedReward (P : Instance n) (i : Fin n)
    {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) :
    (chooseIdentityAfter i t).expectedReward P=(1-t)*(∫ x,x ∂P.law i) := by
  let π := chooseIdentityAfter i t
  have hMP : MeasurePreserving (fun ω : π.World => (ω.1 i,ω.2.1 i))
      (P.worldLaw π.seedLaw) ((P.law i).prod Instance.uniformClock) :=
    (measurePreserving_eval P.law i).prod
      ((measurePreserving_eval (fun _ : Fin n => Instance.uniformClock) i).comp measurePreserving_fst)
  let g : ℝ × ℝ → ℝ := fun z => if t≤z.2 then z.1 else 0
  have hg : Measurable g := Measurable.ite (measurableSet_le measurable_const measurable_snd)
    measurable_fst measurable_const
  calc
    _ = ∫ ω : π.World,g (ω.1 i,ω.2.1 i) ∂P.worldLaw π.seedLaw := by
      apply integral_congr_ae
      filter_upwards [P.world_clocks_mem_unitInterval π.seedLaw] with ω hu
      exact chooseIdentityAfter_reward i t ω.2.2 ω.1 ω.2.1 (hu i).2
    _ = ∫ z,g z ∂(P.law i).prod Instance.uniformClock := hMP.hasLaw.integral_comp hg.aestronglyMeasurable
    _ = _ := by
      have he : g=(fun z : ℝ × ℝ => z.1*((Ici t).indicator (fun _ : ℝ => (1 : ℝ)) z.2)) := by
        funext z
        simp only [g,Set.indicator_apply,Set.mem_Ici]
        split_ifs <;> simp
      rw [he]
      dsimp only
      rw [integral_prod_mul (fun x : ℝ => x) ((Ici t).indicator (fun _ : ℝ => (1 : ℝ)))]
      have hMean : (∫ y,(Ici t).indicator (fun _ : ℝ => (1 : ℝ)) y ∂Instance.uniformClock)=1-t := by
        rw [integral_indicator measurableSet_Ici,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,
          Instance.uniformClock_real_Ici ht0 ht1,mul_one]
      rw [hMean,mul_comm]


/-- A single identity's terminal-window payoff is feasible on every
finite integrable instance, including instances with zero maximum mean. -/
theorem Instance.optimalScalarValue_ge_meanIdentityAfter (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (i : Fin n) {t w c : ℝ}
    (ht0 : 0≤t) (ht1 : t≤1) (hw : 0≤w) (hc : 0≤c) :
    w*((1-t)*(∫ x,x ∂P.law i))+c*(1/2+t-t^2/2)≤optimalScalarValue P w c := by
  let π := RandomizedPolicy.chooseIdentityAfter i t
  have h := scalarObjective_le_optimal π P hP hw hc
  rw [π.scalarObjective_eq P hP,RandomizedPolicy.chooseIdentityAfter_expectedReward P i ht0 ht1,
    RandomizedPolicy.chooseIdentityAfter_expectedDuration P i ht0 ht1] at h
  exact h

lemma Instance.marginalMean_le_expectedMaximum (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (i : Fin n) :
    (∫ x,x ∂P.law i)≤P.expectedMaximum := by
  have hm : MeasurePreserving (fun x : Fin n → ℝ => x i) P.valuesLaw (P.law i) := measurePreserving_eval P.law i
  have hi := hm.integrable_comp_of_integrable (P.integrable_maximum_iff.mp hP i)
  have h := integral_mono hi hP (fun x => Instance.le_maximum x i)
  have he := hm.hasLaw.integral_comp (measurable_id : Measurable (fun x : ℝ => x)).aestronglyMeasurable
  exact he.symm.le.trans h

/-- The finite one-identity competitor separates the prophet benchmark
from every marginal mean whenever the scalar gap is small. -/
theorem Instance.maximum_marginalMean_separation (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (i : Fin n) {μ w : ℝ}
    (hμ : μ≤P.expectedMaximum) (hw : w∈Icc (0 : ℝ) 1) :
    (Real.sqrt 3-1)*(P.expectedMaximum-∫ x,x ∂P.law i)≥
      (Real.sqrt 3-1-optimalCompetitiveRatio)*min μ 1-normalizedScalarGap P w := by
  let R := Real.sqrt 3-1
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hsn : 0≤Real.sqrt 3 := Real.sqrt_nonneg _
  have hR0 : 0≤R := by dsimp [R]; nlinarith only [hs,hsn]
  have hR1 : R≤1 := by dsimp [R]; nlinarith only [hs,hsn]
  have hId : 1/2+(1-R)-(1-R)^2/2=R := by dsimp [R]; nlinarith only [hs]
  have hVal := P.optimalScalarValue_ge_meanIdentityAfter hP i (t := 1-R)
    (sub_nonneg.mpr hR1) (by linarith only [hR0]) hw.1 (sub_nonneg.mpr hw.2)
  rw [sub_sub_cancel,hId] at hVal
  have hC : 0≤R-optimalCompetitiveRatio := by
    have h := optimalCompetitiveRatio_lt_sqrt_three_sub_one
    dsimp [R]
    linarith only [h]
  have hMean : 0≤P.expectedMaximum-∫ x,x ∂P.law i :=
    sub_nonneg.mpr (P.marginalMean_le_expectedMaximum hP i)
  have hBench : min μ 1≤w*P.expectedMaximum+(1-w) := by
    have h₁ := mul_le_mul_of_nonneg_left ((min_le_left μ 1).trans hμ) hw.1
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right μ 1) (sub_nonneg.mpr hw.2)
    nlinarith only [h₁,h₂]
  have hB := mul_le_mul_of_nonneg_left hBench hC
  have hDrop := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hMean hw.2) hR0
  change (Real.sqrt 3-1)*(P.expectedMaximum-∫ x,x ∂P.law i)≥_
  unfold normalizedScalarGap scalarGap
  dsimp only [R] at hVal hB hDrop
  nlinarith only [hVal,hB,hDrop]

end ProphetSecretary.Model
