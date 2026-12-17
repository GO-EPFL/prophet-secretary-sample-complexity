import ProphetSecretary.Statistics.TrueDesignCoefficientIncrements
import ProphetSecretary.Statistics.TrueDesignValueMoments

/-! # Second moments of true-design prefix increments -/

set_option maxHeartbeats 900000
open MeasureTheory
open scoped BigOperators Classical

namespace ProphetSecretary.Model
open ProphetSecretary.Statistics
variable {n k : ℕ} [NeZero k] {Ω : Type*} [MeasurableSpace Ω]

lemma trueDesignPrefixDifference_integrable (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {y : Ω → Reservoir n k} {u : Ω → Fin n → ℝ} {z z' : ℝ} (hz : 0≤z) (hz' : 0≤z')
    (hy : ∀ i j,Measurable fun ω => y ω i j) (hu : ∀ i,Measurable fun ω => u ω i)
    (hb : ∀ᵐ ω ∂ν,∀ i j,y ω i j≤1) :
    Integrable (fun ω => |P.residualPrefixEnvelope (totalEmpiricalInstance (y ω)) 1 z (u ω)-
      P.residualPrefixEnvelope (totalEmpiricalInstance (y ω)) 1 z' (u ω)|^2) ν := by
  have hP := P.integrable_maximum_of_bounded hbound
  have hm := (measurable_trueDesignResidualPrefix P hP hz hy hu).sub
    (measurable_trueDesignResidualPrefix P hP hz' hy hu)
  have hI := ((integrable_trueDesignResidualPrefix_pow P hbound ν hz hy hu hb 2).add
    (integrable_trueDesignResidualPrefix_pow P hbound ν hz' hy hu hb 2)).const_mul 2
  apply hI.mono' ((continuous_abs.measurable.comp hm).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    simp only [Real.norm_eq_abs,Function.comp_apply,Pi.sub_apply,Pi.add_apply,abs_pow,sq_abs]
    nlinarith [sq_nonneg (P.residualPrefixEnvelope (totalEmpiricalInstance (y ω)) 1 z (u ω)+
      P.residualPrefixEnvelope (totalEmpiricalInstance (y ω)) 1 z' (u ω))]

/-- Fixed-clock coefficient increment, retaining the true slope-premium budget. -/
theorem trueDesignPrefix_increment_secondMoment (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (p : Equiv.Perm (Fin n))
    {z z' : ℝ} (hz : 0≤z) (hzz : z<z') (u : Fin n → ℝ)
    (hu : ∀ i,0≤u i) (horder : Instance.HasArrivalOrder u p) :
    (∫ a : (Fin n × Fin k) → ℝ,
      |P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u-
        P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z' u|^2
      ∂P.trainingCoordinateLaw k)≤(z'-z)^2*4*P.premiumSlopeSum z z' u/(k:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hbound
  have hf := measurable_trueOfferSlope P z z' u
  have hb := trueOfferSlope_bounds P hP hz hzz u hu
  have hI := trueDesignPrefixDifference_integrable P hbound (P.trainingCoordinateLaw k) hz (hz.trans hzz.le)
    (y := fun a => reservoirCoordinates.symm a) (u := fun _ => u)
    (fun i j => measurable_pi_apply (i,j)) (fun _ => measurable_const) (trainingCoordinates_unit_ae P hbound)
  have hR := centeredFunctionPrefix_integrable_pow (k:=k) P hf hb u 2
  have h := integral_mono hI (hR.const_mul ((z'-z)^2)) (fun a =>
    (pow_le_pow_left₀ (abs_nonneg _) (trueDesignPrefix_increment_le P hP hzz u a) 2).trans_eq (mul_pow _ _ 2))
  rw [integral_const_mul] at h
  apply h.trans
  have hMoment := centeredFunctionPrefix_secondMoment (k:=k) P hf hb u p horder
  simp_rw [integral_trueOfferSlope P hP] at hMoment
  rw [← P.premiumSlopeSum_eq_sum] at hMoment
  exact (mul_le_mul_of_nonneg_left hMoment (sq_nonneg _)).trans_eq (by ring)

/-- Averaging independent clocks yields an interval-uniform scalar increment constant. -/
theorem trueDesignPrefix_joint_increment_secondMoment (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {z z' : ℝ} (hz : 0≤z) (hzz : z<z') :
    (∫ v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)),
      |P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z v.2-
        P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z' v.2|^2
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤4/(k:ℝ)*(z'-z)^2 := by
  have hP := P.integrable_maximum_of_bounded hbound
  have hp : MeasurePreserving (Prod.fst : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ((Fin n × Fin k) → ℝ))
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) (P.trainingCoordinateLaw k) := measurePreserving_fst
  have hI := trueDesignPrefixDifference_integrable P hbound ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) hz (hz.trans hzz.le)
    (y := fun v => reservoirCoordinates.symm v.1) (u := Prod.snd)
    (fun i j => (measurable_pi_apply (i,j)).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd)
    (hp.quasiMeasurePreserving.ae (trainingCoordinates_unit_ae P hbound))
  rw [integral_prod_symm _ hI]
  have hL := hI.swap.integral_prod_left
  have hU : Integrable (P.premiumSlopeSum z z') (Instance.clocksLaw n) := by
    simpa only [pow_one] using P.integrable_premiumSlopeSum_pow hP hz hzz 1
  have h := integral_mono_ae hL (((hU.const_mul 4).const_mul ((z'-z)^2)).div_const (k:ℝ)) (by
    filter_upwards [Instance.clocks_mem_unitInterval (n:=n),Instance.clocks_pairwise_distinct (n:=n)] with u hu hd
    obtain ⟨p,horder⟩ := Instance.exists_arrivalOrder hd
    simpa only [Function.comp_def,Prod.swap,mul_assoc] using trueDesignPrefix_increment_secondMoment (k:=k) P hbound p hz hzz u (fun i => (hu i).1) horder)
  simp only [integral_div,integral_const_mul] at h
  calc
    _ ≤ (z'-z)^2*(4*∫ u,P.premiumSlopeSum z z' u ∂Instance.clocksLaw n)/(k:ℝ) := h
    _ = ((z'-z)^2*4/(k:ℝ))*(∫ u,P.premiumSlopeSum z z' u ∂Instance.clocksLaw n) := by ring
    _ ≤ ((z'-z)^2*4/(k:ℝ))*1 := mul_le_mul_of_nonneg_left (P.integral_premiumSlopeSum_bounds hP hz hzz).2 (by positivity)
    _ = _ := by ring

end ProphetSecretary.Model
