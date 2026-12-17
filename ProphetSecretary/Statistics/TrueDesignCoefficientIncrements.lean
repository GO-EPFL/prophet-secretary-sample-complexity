import ProphetSecretary.Statistics.BoundedFunctionPrefix
import ProphetSecretary.Statistics.TrueDesignPrefixContinuity
import ProphetSecretary.Statistics.PremiumSlopes

/-!
# True-design coefficient increments

The normalized decrease of a positive-part offer is a deterministic
function in `[0,1]`. Its mean is the true premium difference quotient.
The centered-function prefix estimate consequently controls all scalar
increments before coefficient selection.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace ProphetSecretary.Model
open ProphetSecretary.Statistics
variable {n k : ℕ} [NeZero k]

noncomputable def trueOfferSlope (P : Instance n) (z z' : ℝ) (u : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  (max (max 0 x-P.continuationAtArrival 1 z (fun _ => 0) u i) 0-
    max (max 0 x-P.continuationAtArrival 1 z' (fun _ => 0) u i) 0)/(z'-z)

omit [NeZero k] in
lemma measurable_trueOfferSlope (P : Instance n) (z z' : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    Measurable (trueOfferSlope P z z' u i) := by unfold trueOfferSlope; fun_prop

omit [NeZero k] in
lemma trueOfferSlope_bounds (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z z' : ℝ} (hz : 0≤z) (hzz : z<z') (u : Fin n → ℝ) (hu : ∀ i,0≤u i) (i : Fin n) (x : ℝ) :
    0≤trueOfferSlope P z z' u i x ∧ trueOfferSlope P z z' u i x≤1 := by
  have hθ := P.continuationAtArrival_coefficient_difference hP hz hzz.le u i
  have hp := positivePart_threshold_difference (max 0 x) (sub_nonneg.mp hθ.1)
  have hd := sub_pos.mpr hzz
  refine ⟨div_nonneg hp.1 hd.le, (div_le_iff₀ hd).mpr ?_⟩
  have hs : max (0:ℝ) (1-u i)≤1 := max_le zero_le_one (by linarith [hu i])
  have h := mul_le_mul_of_nonneg_left hs hd.le
  change _ ≤ 1*(z'-z)
  nlinarith [hp.2,hθ.2]

omit [NeZero k] in
lemma integral_trueOfferSlope (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (z z' : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    (∫ x,trueOfferSlope P z z' u i x ∂P.law i)=P.clockPremiumSlope z z' u i := by
  let θ := P.continuationAtArrival 1 z (fun _ => 0) u i
  let θ' := P.continuationAtArrival 1 z' (fun _ => 0) u i
  have hI (v : ℝ) : Integrable (fun x => max (max 0 x-v) 0) (P.law i) :=
    (((integrable_const 0).sup (P.integrable_maximum_iff.mp hP i)).sub (integrable_const v)).sup (integrable_const 0)
  have he (v : ℝ) : (∫ x,max (max 0 x-v) 0 ∂P.law i)=positivePremium (P.law i) 1 v := by
    apply integral_congr_ae
    filter_upwards [P.nonnegative i] with x hx
    simp only [max_eq_right hx,one_mul]
  change (∫ x,(max (max 0 x-θ) 0-max (max 0 x-θ') 0)/(z'-z) ∂P.law i)=_
  rw [integral_div,integral_sub (hI θ) (hI θ'),he θ,he θ']
  rfl

lemma trueDesign_residual_increment_eq (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (z z' : ℝ) (u : Fin n → ℝ) (a : (Fin n × Fin k) → ℝ) (i : Fin n) :
    (P.transitionResidual (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u i-
      P.transitionResidual (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z' u i)/(z'-z)=
      -centeredFunctionRow P (trueOfferSlope P z z' u) a i := by
  rw [trueDesign_transitionResidual_eq_neg_row,trueDesign_transitionResidual_eq_neg_row]
  unfold fixedPremiumRow centeredFunctionRow
  simp only [← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_trueOfferSlope P hP]
  unfold Instance.empiricalPremiumJump trueOfferSlope Instance.clockPremiumSlope Instance.clockPremium
  ring

lemma trueDesignPrefix_increment_le (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z z' : ℝ} (hzz : z<z') (u : Fin n → ℝ) (a : (Fin n × Fin k) → ℝ) :
    |P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u-
      P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z' u|≤
      (z'-z)*prefixEnvelope u (centeredFunctionRow P (trueOfferSlope P z z' u) a) := by
  have h := abs_prefixEnvelope_sub_le_normalized u
    (P.transitionResidual (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u)
    (P.transitionResidual (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z' u) (sub_pos.mpr hzz)
  have he := funext (trueDesign_residual_increment_eq P hP z z' u a)
  rw [he] at h
  have hneg := prefixEnvelope_neg u (centeredFunctionRow P (trueOfferSlope P z z' u) a)
  change prefixEnvelope u (fun i => -centeredFunctionRow P (trueOfferSlope P z z' u) a i)=_ at hneg
  rw [hneg] at h
  exact h

end ProphetSecretary.Model
