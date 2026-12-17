import ProphetSecretary.Model.TwoOfferCompetitiveBound
import ProphetSecretary.Reach.Robust
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.HasLaw

/-! # The two-offer scalar witness in `eq:strict-competitive` -/

open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def weightedTwoOfferWitness : Instance 2 :=
  twoOfferJackpot ⟨2/7,by norm_num⟩ (3/2) (by norm_num)

lemma weightedTwoOfferWitness_integrable :
    Integrable Instance.maximum weightedTwoOfferWitness.valuesLaw := twoOfferJackpot_integrable _ _ _

private lemma clock_integral (f : ℝ → ℝ) :
    (∫ t,f t ∂Instance.uniformClock)=∫ t in (0:ℝ)..1,f t := by
  rw [Instance.uniformClock,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

private lemma premium_clock {a u : ℝ} (hu : 0≤u) (hua : u≤a) :
    (∫ t,Instance.oneOfferPremium 1 u (a,t) ∂Instance.uniformClock)=a-u/2 := by
  have he : (fun t => Instance.oneOfferPremium 1 u (a,t))=ᵐ[Instance.uniformClock]
      (fun t => a-u+u*t) := by
    filter_upwards [show ∀ᵐ t ∂Instance.uniformClock,t∈Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc] with t ht
    unfold Instance.oneOfferPremium
    rw [one_mul,max_eq_right (by nlinarith [mul_nonneg hu ht.1])]
    ring
  rw [integral_congr_ae he,clock_integral]
  rw [intervalIntegral.integral_add (f:=fun _ : ℝ => a-u) (g:=fun t => u*t)
    intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  norm_num
  ring

private lemma premium_clock_zero {u : ℝ} (hu : 0≤u) :
    (∫ t,Instance.oneOfferPremium 1 u (0,t) ∂Instance.uniformClock)=0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [show ∀ᵐ t ∂Instance.uniformClock,t∈Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Instance.oneOfferPremium,mul_zero,zero_sub]
  exact max_eq_left (neg_nonpos.mpr (mul_nonneg hu (sub_nonneg.mpr ht.2)))

private lemma singleton_scalar (P : Instance n) (hn : n=1) (hP : Integrable Instance.maximum P.valuesLaw)
    (i : Fin n) {u : ℝ} (hu : 0≤u) :
    optimalScalarValue P 1 u=u+∫ x,(∫ t,Instance.oneOfferPremium 1 u (x,t) ∂Instance.uniformClock) ∂P.law i := by
  subst n
  have hi : i=0 := Subsingleton.elim _ _
  rw [hi,P.optimalScalarValue_oneOffer hP zero_le_one hu]
  rw [integral_prod _ (P.integrable_oneOfferPremium hP 1 u)]

private lemma child_scalar (P : Instance 2) (hP : Integrable Instance.maximum P.valuesLaw)
    (i : Fin 2) {u : ℝ} (hu : 0≤u) :
    optimalScalarValue (P.restrictTo (remainingSet i)) 1 u=
      u+∫ x,(∫ t,Instance.oneOfferPremium 1 u (x,t) ∂Instance.uniformClock) ∂P.law i.rev := by
  have hcard : (remainingSet i).card=1 := by simp [remainingSet]
  let j : Fin (remainingSet i).card := ⟨0,by rw [hcard]; norm_num⟩
  have h := singleton_scalar (P.restrictTo (remainingSet i)) hcard (P.restrictTo_integrable_maximum _ hP) j hu
  have he : stateEmbedding (remainingSet i) j=i.rev := finTwo_eq_rev_of_ne i _ (stateEmbedding_remaining_ne i j)
  change optimalScalarValue (P.restrictTo (remainingSet i)) 1 u=
    u+∫ x,(∫ t,Instance.oneOfferPremium 1 u (x,t) ∂Instance.uniformClock) ∂P.law (stateEmbedding (remainingSet i) j) at h
  rwa [he] at h

lemma weightedTwoOfferWitness_child_zero {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    weightedTwoOfferWitness.continuationValue (remainingSet 0) u 1 1=3/7+6*u/7 := by
  unfold Instance.continuationValue
  rw [one_mul,child_scalar _ weightedTwoOfferWitness_integrable _ hu.1]
  change u+(∫ x,(∫ t,Instance.oneOfferPremium 1 u (x,t) ∂Instance.uniformClock)
    ∂jackpotLaw (Measure.dirac 0) ⟨2/7,by norm_num⟩ (3/2))=_
  rw [integral_jackpotLaw (integrable_dirac (by simp))]
  simp only [integral_dirac,premium_clock_zero hu.1,premium_clock hu.1 (by linarith only [hu.2] : u≤(3/2:ℝ))]
  norm_num
  ring

lemma weightedTwoOfferWitness_child_one {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    weightedTwoOfferWitness.continuationValue (remainingSet 1) u 1 1=1+u/2 := by
  unfold Instance.continuationValue
  rw [one_mul,child_scalar _ weightedTwoOfferWitness_integrable _ hu.1]
  change u+(∫ x,(∫ t,Instance.oneOfferPremium 1 u (x,t) ∂Instance.uniformClock) ∂Measure.dirac 1)=_
  rw [integral_dirac,premium_clock hu.1 hu.2]
  ring

private lemma child_max_zero {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    weightedTwoOfferWitness.childMaximum 0 1 1 u=max 1 (3/7+6*u/7) := by
  change (∫ x,max (1*x) (weightedTwoOfferWitness.continuationValue (remainingSet 0) u 1 1)
    ∂Measure.dirac 1)=_
  rw [weightedTwoOfferWitness_child_zero hu]
  simp

private lemma child_max_one {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    weightedTwoOfferWitness.childMaximum 1 1 1 u=8/7+5*u/14 := by
  change (∫ x,max (1*x) (weightedTwoOfferWitness.continuationValue (remainingSet 1) u 1 1)
    ∂jackpotLaw (Measure.dirac 0) ⟨2/7,by norm_num⟩ (3/2))=_
  rw [weightedTwoOfferWitness_child_one hu,integral_jackpotLaw (integrable_dirac (by simp))]
  simp only [integral_dirac,one_mul,max_eq_right (by linarith only [hu.1] : (0:ℝ)≤1+u/2),
    max_eq_left (by linarith only [hu.2] : 1+u/2≤(3/2:ℝ))]
  norm_num
  ring

private lemma quadratic_integral (a b c l r : ℝ) :
    (∫ t in l..r,a+b*t+c*t^2)=a*(r-l)+b*(r^2-l^2)/2+c*(r^3-l^3)/3 := by
  rw [intervalIntegral.integral_add (f:=fun t => a+b*t) (g:=fun t => c*t^2)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_add (f:=fun _ : ℝ => a) (g:=fun t => b*t)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul (c) (fun t : ℝ => t^2),
    intervalIntegral.integral_const_mul (b) (fun t : ℝ => t)]
  simp only [intervalIntegral.integral_const,integral_id,integral_pow,smul_eq_mul]
  norm_num
  ring

/-- Exact two-offer weighted stopping value in `app:reward-reach`. -/
theorem weightedTwoOfferWitness_scalar : optimalScalarValue weightedTwoOfferWitness 1 1=296/189 := by
  let P := weightedTwoOfferWitness
  have hB := P.remainingScalarValue_eq_interval (n:=1) weightedTwoOfferWitness_integrable
    (w:=1) (c:=1) (u:=1) (by norm_num) (by norm_num) (by norm_num)
  simp only [remainingScalarValue,one_mul,pow_one] at hB
  change optimalScalarValue P 1 1=∑ i : Fin 2,∫ t in (0:ℝ)..1,(1-t)*(t+P.childMaximum i 1 1 (1-t)) at hB
  rw [Fin.sum_univ_two] at hB
  let f := fun t : ℝ => (1-t)*(t+max 1 (3/7+6*(1-t)/7))
  let g := fun t : ℝ => (1-t)*(t+8/7+5*(1-t)/14)
  have hValue : optimalScalarValue P 1 1=(∫ t in (0:ℝ)..1,f t)+(∫ t in (0:ℝ)..1,g t) := by
    rw [hB]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t∈Icc (0:ℝ) 1 := by simpa using ht
      change (1-t)*(t+weightedTwoOfferWitness.childMaximum 0 1 1 (1-t))=f t
      rw [child_max_zero (show 1-t∈Icc (0:ℝ) 1 by constructor <;> linarith [ht'.1,ht'.2])]
    · apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t∈Icc (0:ℝ) 1 := by simpa using ht
      change (1-t)*(t+weightedTwoOfferWitness.childMaximum 1 1 1 (1-t))=g t
      rw [child_max_one (show 1-t∈Icc (0:ℝ) 1 by constructor <;> linarith [ht'.1,ht'.2])]
      dsimp only [g]
      ring
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hf0 : (∫ t in (0:ℝ)..(1/3:ℝ),f t)=206/567 := by
    calc
      _ = ∫ t in (0:ℝ)..(1/3:ℝ),(9/7:ℝ)+(-8/7)*t+(-1/7)*t^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t∈Icc (0:ℝ) (1/3:ℝ) := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1/3)] using ht
        dsimp only [f]
        rw [max_eq_right (by linarith only [ht'.2] : (1:ℝ)≤3/7+6*(1-t)/7)]
        ring
      _ = _ := by rw [quadratic_integral]; norm_num
  have hf1 : (∫ t in (1/3:ℝ)..1,f t)=28/81 := by
    calc
      _ = ∫ t in (1/3:ℝ)..1,(1:ℝ)+0*t+(-1)*t^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t∈Icc (1/3:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (1/3:ℝ)≤1)] using ht
        dsimp only [f]
        rw [max_eq_left (by linarith only [ht'.1] : (3/7:ℝ)+6*(1-t)/7≤1)]
        ring
      _ = _ := by rw [quadratic_integral]; norm_num
  have hg : (∫ t in (0:ℝ)..1,g t)=6/7 := by
    calc
      _ = ∫ t in (0:ℝ)..1,(3/2:ℝ)+(-6/7)*t+(-9/14)*t^2 := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only [g]
        ring
      _ = _ := by rw [quadratic_integral]; norm_num
  have hsplit : (∫ t in (0:ℝ)..(1/3:ℝ),f t)+(∫ t in (1/3:ℝ)..1,f t)=∫ t in (0:ℝ)..1,f t :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (1/3)) (hf.intervalIntegrable (1/3) 1)
  change optimalScalarValue P 1 1=296/189
  rw [hValue,←hsplit,hf0,hf1,hg]
  norm_num

lemma weightedTwoOfferWitness_expectedMaximum : weightedTwoOfferWitness.expectedMaximum=8/7 := by
  let P := weightedTwoOfferWitness
  have hX : ∀ᵐ x ∂P.valuesLaw,x (0:Fin 2)=1 := by
    have h : ∀ᵐ x ∂P.law (0:Fin 2),x=(1:ℝ) := by simp [P,weightedTwoOfferWitness]
    exact (measurePreserving_eval P.law 0).quasiMeasurePreserving.ae h
  have hmax : Instance.maximum=ᵐ[P.valuesLaw] fun x => max (x (1:Fin 2)) 1 := by
    filter_upwards [hX] with x hx
    apply le_antisymm
    · apply Instance.maximum_le x (zero_le_one.trans (le_max_right _ _))
      intro i
      fin_cases i
      · change x (0:Fin 2)≤max (x (1:Fin 2)) 1
        rw [hx]
        exact le_max_right _ _
      · exact le_max_left _ _
    · exact max_le (Instance.le_maximum x 1) (by simpa only [hx] using Instance.le_maximum x 0)
  have hI : (∫ x,max x 1 ∂P.law 1)=(8/7:ℝ) := by
    change (∫ x,max x 1 ∂jackpotLaw (Measure.dirac 0) ⟨2/7,by norm_num⟩ (3/2))=_
    rw [integral_jackpotLaw (integrable_dirac (by simp))]
    norm_num
  change (∫ x,Instance.maximum x ∂P.valuesLaw)=_
  rw [integral_congr_ae hmax]
  have hMeas : Measurable (fun x : ℝ => max x 1) := measurable_id.max measurable_const
  have hMap := (measurePreserving_eval P.law (1:Fin 2)).hasLaw.integral_comp hMeas.aestronglyMeasurable
  exact hMap.trans hI

/-- The rational strict bound displayed in `eq:strict-competitive`. -/
theorem optimalCompetitiveRatio_le_twoOffer_scalar : optimalCompetitiveRatio≤296/405 := by
  have h := globalScalar_inequality_of_integrable weightedTwoOfferWitness weightedTwoOfferWitness_integrable
    (w:=1) (c:=1) zero_le_one zero_le_one
  rw [weightedTwoOfferWitness_expectedMaximum,weightedTwoOfferWitness_scalar] at h
  nlinarith only [h]

lemma twoOffer_scalar_bound_lt_sqrtThree : (296/405:ℝ)<731/1000 ∧ (731/1000:ℝ)<Real.sqrt 3-1 := by
  have hSq := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hPos := Real.sqrt_nonneg (3:ℝ)
  constructor
  · norm_num
  · nlinarith only [hSq,hPos]

end ProphetSecretary.Model
