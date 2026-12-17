import ProphetSecretary.Probability.ResamplingCovariance
import ProphetSecretary.Model.SingleIdentityAfter

/-!
# Candidate score variation in the terminal window

The candidate clock is independent of both value copies. The resulting
bound uses the eligible mean and remains uniform in the number of offers.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

/-- Terminal resampling variation costs at most twice window times mean. -/
theorem Instance.resampling_terminal_variation (P : Instance n) (ν : Measure Seed)
    [IsProbabilityMeasure ν] (i : Fin n) {s : ℝ} (hs0 : 0≤s) (hs1 : s≤1)
    (y : ℝ → ℝ) (hy : Measurable y) (hyB : ∀ a,y a∈Icc (0:ℝ) 1) :
    (∫ z : World n Seed × ℝ,if 1-s≤z.1.2.1 i then |y (z.1.1 i)-y z.2| else 0
      ∂(P.worldLaw ν).prod (P.law i))≤2*s*(∫ a,y a ∂P.law i) := by
  let μ := P.worldLaw ν
  let ρ := μ.prod (P.law i)
  let C : ℝ → ℝ := fun t => if 1-s≤t then 1 else 0
  let L : World n Seed → ℝ := fun ω => C (ω.2.1 i)
  let Y : World n Seed → ℝ := fun ω => y (ω.1 i)
  have hC : Measurable C := Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const
  have hCB : ∀ t,|C t|≤1 := fun t => by dsimp only [C]; split_ifs <;> norm_num
  have hL : Measurable L := hC.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hY : Measurable Y := hy.comp ((measurable_pi_apply i).comp measurable_fst)
  have hCI : Integrable C Instance.uniformClock := Integrable.of_bound hC.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hCB t)
  have hLI : Integrable L μ := Integrable.of_bound hL.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hCB (ω.2.1 i))
  have hyI : Integrable y (P.law i) := Integrable.of_bound hy.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hyB a).1] using (hyB a).2)
  have hYL : Integrable (fun ω => Y ω*L ω) μ := by
    apply Integrable.of_bound (hY.mul hL).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      change ‖Y ω*L ω‖≤1
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hyB (ω.1 i)).1]
      exact mul_le_one₀ (hyB _).2 (abs_nonneg _) (hCB _)
  have hClock : (∫ t,C t ∂Instance.uniformClock)=s := by
    have h := integral_indicator_one (μ:=Instance.uniformClock) (measurableSet_Ici (a:=1-s))
    have he : (∫ t,C t ∂Instance.uniformClock)=Instance.uniformClock.real (Ici (1-s)) := by
      simpa only [C,Set.indicator_apply,mem_Ici,Pi.one_apply] using h
    rw [he,Instance.uniformClock_real_Ici (by linarith only [hs1]) (by linarith only [hs0])]
    ring
  have hLmean : (∫ ω,L ω ∂μ)=s := by
    have hp := P.world_clock_measurePreserving ν i
    have he : (∫ ω,L ω ∂μ)=∫ t,C t ∂Instance.uniformClock := hp.hasLaw.integral_comp hC.aestronglyMeasurable
    exact he.trans hClock
  have hOldMean : (∫ ω,Y ω*L ω ∂μ)=(∫ a,y a ∂P.law i)*s := by
    have hp := P.world_candidate_measurePreserving ν i
    have he : (∫ ω,Y ω*L ω ∂μ)=∫ z : ℝ×ℝ,y z.1*C z.2 ∂(P.law i).prod Instance.uniformClock :=
      hp.hasLaw.integral_comp ((hy.comp measurable_fst).mul (hC.comp measurable_snd)).aestronglyMeasurable
    rw [he,integral_prod_mul,hClock]
  let G : World n Seed × ℝ → ℝ := fun z => (Y z.1+y z.2)*L z.1
  have hGI : Integrable G ρ := by
    have h₁ := hYL.comp_fst (P.law i)
    have h₂ := hLI.mul_prod hyI
    have he : G=(fun z : World n Seed × ℝ => Y z.1*L z.1+L z.1*y z.2) := by funext z; dsimp only [G]; ring
    rw [he]
    exact h₁.add h₂
  have hDiff : Measurable (fun z : World n Seed × ℝ => y (z.1.1 i)-y z.2) :=
    (hy.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).sub
      (hy.comp measurable_snd)
  have hTime : Measurable (fun z : World n Seed × ℝ => z.1.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hFI : Integrable (fun z : World n Seed × ℝ =>
      if 1-s≤z.1.2.1 i then |y (z.1.1 i)-y z.2| else 0) ρ := by
    apply Integrable.of_bound (Measurable.ite
      (measurableSet_le measurable_const hTime) (by simpa only [Real.norm_eq_abs] using hDiff.norm) measurable_const).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      split_ifs
      · rw [Real.norm_eq_abs,abs_abs]
        exact abs_le.mpr ⟨by linarith only [(hyB (z.1.1 i)).1,(hyB z.2).2],
          by linarith only [(hyB (z.1.1 i)).2,(hyB z.2).1]⟩
      · norm_num
  have h := integral_mono hFI hGI (fun z => by
    dsimp only [G,Y,L,C]
    split_ifs
    · rw [mul_one]
      exact (abs_sub (y (z.1.1 i)) (y z.2)).trans_eq (by
        rw [abs_of_nonneg (hyB _).1,abs_of_nonneg (hyB _).1])
    · simp only [mul_zero,le_refl])
  have hGmean : (∫ z,G z ∂ρ)=2*s*(∫ a,y a ∂P.law i) := by
    have he : G=(fun z : World n Seed × ℝ => Y z.1*L z.1+L z.1*y z.2) := by funext z; dsimp only [G]; ring
    rw [he,integral_add (hYL.comp_fst (P.law i)) (hLI.mul_prod hyI),
      integral_fun_fst (fun ω => Y ω*L ω),integral_prod_mul,hOldMean,hLmean]
    simp only [probReal_univ,one_smul]
    ring
  exact h.trans_eq hGmean

end ProphetSecretary.Model
