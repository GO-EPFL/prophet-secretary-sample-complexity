import ProphetSecretary.Statistics.TrueDesignPrefixBridge
import ProphetSecretary.Statistics.EmpiricalJointMoments

/-!
# True-design residuals under the empirical sampling law

True continuation thresholds are fixed before the training array is drawn.
The residual is the negative of a centered empirical row average. All
joint moments use the independent training and arrival-clock laws.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics

lemma prefixEnvelope_neg {n : ℕ} (u ξ : Fin n → ℝ) : prefixEnvelope u (-ξ)=prefixEnvelope u ξ := by
  have he (j : Option (Fin n)) : prefixSum u (-ξ) j= -prefixSum u ξ j := by
    cases j with
    | none => simp only [prefixSum,Pi.neg_apply,Finset.sum_neg_distrib]
    | some i =>
      simp only [prefixSum,Pi.neg_apply,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  unfold prefixEnvelope
  simp only [he,abs_neg]

end ProphetSecretary.Statistics

namespace ProphetSecretary.Model
open ProphetSecretary.Statistics ProphetSecretary.Probability
variable {n k : ℕ} [NeZero k]

lemma trueDesign_transitionResidual_eq_neg_row (P : Instance n) (z : ℝ) (u : Fin n → ℝ)
    (a : (Fin n × Fin k) → ℝ) (i : Fin n) :
    P.transitionResidual (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u i=
      -fixedPremiumRow P (P.continuationAtArrival 1 z (fun _ => 0) u) a i := by
  let θ := P.continuationAtArrival 1 z (fun _ => 0) u i
  have he : positivePremium ((totalEmpiricalInstance (reservoirCoordinates.symm a)).law i) 1 θ=
      (k:ℝ)⁻¹*∑ j : Fin k,max (max 0 (a (i,j))-θ) 0 := by
    rw [positivePremium,totalEmpiricalInstance_integral]
    simp only [one_mul]
    rfl
  change positivePremium (P.law i) 1 θ-positivePremium ((totalEmpiricalInstance (reservoirCoordinates.symm a)).law i) 1 θ = _
  rw [he]
  simp only [fixedPremiumRow,Instance.empiricalPremiumJump,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hk : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  change _ = -((k:ℝ)⁻¹ * ((∑ j : Fin k,max (max 0 (a (i,j))-θ) 0)-(k:ℝ)*positivePremium (P.law i) 1 θ))
  field_simp
  ring

lemma trueDesign_residualPrefix_eq (P : Instance n) (z : ℝ) (u : Fin n → ℝ)
    (a : (Fin n × Fin k) → ℝ) :
    P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u=
      prefixEnvelope u (fixedPremiumRow P (P.continuationAtArrival 1 z (fun _ => 0) u) a) := by
  unfold Instance.residualPrefixEnvelope
  have he := funext (trueDesign_transitionResidual_eq_neg_row P z u a)
  rw [he]
  exact prefixEnvelope_neg _ _

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_trueDesignResidualPrefix (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {y : Ω → Reservoir n k} {u : Ω → Fin n → ℝ} {z : ℝ} (hz : 0≤z)
    (hy : ∀ i j,Measurable fun ω => y ω i j) (hu : ∀ i,Measurable fun ω => u ω i) :
    Measurable fun ω => P.residualPrefixEnvelope (totalEmpiricalInstance (y ω)) 1 z (u ω) := by
  apply measurable_prefixEnvelope hu
  intro i
  have hT := P.measurable_continuationAtArrival hP (by norm_num : (0:ℝ)<1) hz (x := fun _ _ => 0) (fun _ => measurable_const) hu i
  have hp := (positivePremium_continuous (P.law i) (P.integrable_maximum_iff.mp hP i) 1).measurable.comp hT
  have he : Measurable (fun ω => (k:ℝ)⁻¹ * ∑ j : Fin k,max (max 0 (y ω i j)-P.continuationAtArrival 1 z (fun _ => 0) (u ω) i) 0) := (Finset.measurable_sum Finset.univ (fun j _ =>
    ((measurable_const.max (hy i j)).sub hT).max measurable_const)).const_mul (k:ℝ)⁻¹
  convert hp.sub he using 1
  funext ω
  unfold Instance.transitionResidual Instance.lawResidual
  simp only [positivePremium]
  rw [totalEmpiricalInstance_integral]
  simp only [one_mul]
  simp only [Pi.sub_apply,Function.comp_apply,positivePremium,one_mul]

lemma trueDesignResidualPrefix_le_card (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (y : Reservoir n k) (hy : ∀ i j,y i j≤1)
    {z : ℝ} (hz : 0≤z) (u : Fin n → ℝ) :
    P.residualPrefixEnvelope (totalEmpiricalInstance y) 1 z u≤n := by
  apply (prefixEnvelope_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin n,(1:ℝ) := Finset.sum_le_sum (fun i _ => P.abs_transitionResidual_le_one_unitBounds _ hbound
      (totalEmpiricalInstance_bounded y zero_le_one hy) hz u i)
    _ = n := by simp

lemma integrable_trueDesignResidualPrefix_pow (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {y : Ω → Reservoir n k} {u : Ω → Fin n → ℝ} {z : ℝ} (hz : 0≤z)
    (hy : ∀ i j,Measurable fun ω => y ω i j) (hu : ∀ i,Measurable fun ω => u ω i)
    (hb : ∀ᵐ ω ∂ν,∀ i j,y ω i j≤1) (r : ℕ) :
    Integrable (fun ω => P.residualPrefixEnvelope (totalEmpiricalInstance (y ω)) 1 z (u ω)^r) ν := by
  apply Integrable.of_bound ((measurable_trueDesignResidualPrefix P (P.integrable_maximum_of_bounded hbound) hz hy hu).pow_const r).aestronglyMeasurable ((n:ℝ)^r)
  filter_upwards [hb] with ω hω
  have h0 : 0≤P.residualPrefixEnvelope (totalEmpiricalInstance (y ω)) 1 z (u ω) := prefixEnvelope_nonnegative _ _
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h0 r)]
  exact pow_le_pow_left₀ (prefixEnvelope_nonnegative _ _) (trueDesignResidualPrefix_le_card P hbound (y ω) hω hz (u ω)) r

end ProphetSecretary.Model
