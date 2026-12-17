import ProphetSecretary.Model.CapMassExcess
import ProphetSecretary.Model.HalfIntervalReplay
import ProphetSecretary.Reach.CapStrictReach
import ProphetSecretary.Reach.Clipping

/-!
# Strict reward bonus after lifting a capped optimizer

A positive duration floor turns the cap-specific reach inequality into a
squared excess-mean bonus. The lifted rule observes original values only
through their capped displays.
-/
open MeasureTheory Set
open scoped Classical NNReal BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The quantitative bonus used at the reward-only endpoint. -/
theorem Instance.cap_optimizer_strict_bonus (P : Instance n) (h : ℝ≥0) {H e : ℝ}
    (hH : 0<H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H) (he : 0≤e)
    (heq : e=P.tailSum h)
    (hV : optimalScalarValue (P.cap h) 1 e≤(h:ℝ))
    (hT : 1/30≤((P.cap h).valuePolicy ((P.cap h).integrable_maximum_of_bounded (P.cap_bounded h))
      zero_le_one he).expectedDuration (P.cap h)) :
    optimalScalarValue (P.cap h) 1 e+
      (∑ i,(∫ x,tailValue h x ∂P.law i)^2)/(1800*H)≤optimalScalarValue P 1 0 := by
  let Q := P.cap h
  have hP := P.integrable_maximum_of_bounded hcap
  have hQ := (P.cap h).integrable_maximum_of_bounded (P.cap_bounded h)
  let π := Q.valuePolicy hQ zero_le_one he
  haveI : Subsingleton π.Seed := by change Subsingleton Unit; infer_instance
  let a (i : Fin n) := ∫ x,tailValue h x ∂P.law i
  let q (i : Fin n) := π.rule.reachProbability Q π.seedLaw i
  let T := π.expectedDuration Q
  have ha0 (i : Fin n) : 0≤a i := integral_nonneg (tailValue_nonnegative h)
  have hacc : ∀ᵐ ω : π.World ∂Q.worldLaw π.seedLaw,
      π.rule.AcceptsReachedCap h ω.2.2 ω.1 ω.2.1 := by
    filter_upwards [Q.world_clocks_mem_unitInterval π.seedLaw] with ω hu
    intro i _ hxi
    have hseed : ω.2.2=() := Subsingleton.elim _ _
    rw [hseed]
    apply Q.valueThreshold_accepts_cap hQ (by norm_num : (0:ℝ)<1) he ω.1 ω.2.1 i (hu i).1
    rw [hxi,div_one]
    exact hV
  have hq (i : Fin n) : T≤q i := thresholdPolicy.meanDuration_le_reachProbability _
    (Q.valueThreshold_monotone hQ (by norm_num : (0:ℝ)<1) he)
    (Q.valueThreshold_policy_isMeasurable hQ zero_le_one he) Q (Measure.dirac ()) i
  have hbonus (i : Fin n) : (a i)^2/(1800*H)≤a i*(q i-T) := by
    have hs := thresholdPolicy.strict_reach_cap_ae
      (fun (_ : Unit) A t j => Q.valueThreshold 1 e A t j)
      (Q.valueThreshold_monotone hQ (by norm_num : (0:ℝ)<1) he)
      (Q.valueThreshold_policy_isMeasurable hQ zero_le_one he) Q (Measure.dirac ()) i (h:ℝ)
      (hacc.mono fun ω hω hxi hr => hω i hr hxi)
    change (Q.law i).real {(h:ℝ)}*(q i)^2/2≤q i-T at hs
    have hmass := P.tailMean_le_capMass h hH.le hcap i
    change a i≤H*(Q.law i).real {(h:ℝ)} at hmass
    have hq30 : 1/30≤q i := hT.trans (hq i)
    have hqsq : (1:ℝ)/900≤(q i)^2 := by nlinarith only [hq30]
    have hprod := mul_le_mul_of_nonneg_left hqsq (measureReal_nonneg : 0≤(Q.law i).real {(h:ℝ)})
    have hreach : (Q.law i).real {(h:ℝ)}/1800≤q i-T := by nlinarith only [hs,hprod]
    have hratio : a i/(1800*H)≤(Q.law i).real {(h:ℝ)}/1800 := by
      apply (div_le_iff₀ (by positivity : 0<1800*H)).mpr
      nlinarith only [hmass]
    have hm := mul_le_mul_of_nonneg_left (hratio.trans hreach) (ha0 i)
    simpa only [← mul_div_assoc,← sq] using hm
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hbonus i)
  rw [← Finset.sum_div] at hsum
  have hLift := π.expectedReward_cap_pullback_eq_tail_gain P h hP hacc
  have hObj := Q.valuePolicy_optimal hQ (by norm_num : (0:ℝ)<1) he
  have hBound := scalarObjective_le_optimal
    (π.pullbackValues (capValue h) (measurable_capValue h)) P hP zero_le_one le_rfl
  rw [RandomizedPolicy.scalarObjective_eq _ P hP,one_mul,zero_mul,add_zero,hLift] at hBound
  have hObjEq : optimalScalarValue Q 1 e=π.expectedReward Q+e*T := by
    rw [← hObj,π.scalarObjective_eq Q hQ,one_mul]
  have hsumEq : (∑ i,a i*(q i-T))=(∑ i,q i*a i)-e*T := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    rw [heq]
    change _=_-(∑ i,a i)*T
    congr 1
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  change _+(∑ i,a i^2)/(1800*H)≤_
  rw [hsumEq] at hsum
  change π.expectedReward Q+(∑ i,q i*a i)≤optimalScalarValue P 1 0 at hBound
  rw [hObjEq]
  linarith only [hsum,hBound]

end ProphetSecretary.Model
