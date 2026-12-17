import ProphetSecretary.Statistics.TrueDesignResidual

/-!
# Mean-square scalar-value comparison at true continuations

The fixed-clock true-design prefix has second moment at most four times
the true premium budget divided by the sample size. Jensen over the
independent clocks and the exact premium-mean identity give the scalar
value error bound, with no reoptimization bias term.
-/

set_option maxHeartbeats 900000

open MeasureTheory
open scoped BigOperators Classical

namespace ProphetSecretary.Model
open ProphetSecretary.Statistics ProphetSecretary.Probability
variable {n k : ℕ} [NeZero k]

lemma trueDesignPrefix_integrable_pow (P : Instance n) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    {z : ℝ} (hz : 0≤z) (u : Fin n → ℝ) (r : ℕ) :
    Integrable (fun a : (Fin n × Fin k) → ℝ =>
      P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u ^ r)
      (P.trainingCoordinateLaw k) :=
  integrable_trueDesignResidualPrefix_pow P hbound (P.trainingCoordinateLaw k) hz
    (y := fun a => reservoirCoordinates.symm a) (u := fun _ => u)
    (fun i j => measurable_pi_apply (i,j)) (fun _ => measurable_const) (trainingCoordinates_unit_ae P hbound) r

lemma trueDesignPrefix_joint_integrable_pow (P : Instance n) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    {z : ℝ} (hz : 0≤z) (r : ℕ) :
    Integrable (fun v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) =>
      P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z v.2 ^ r)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) := by
  have hp : MeasurePreserving (Prod.fst : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ((Fin n × Fin k) → ℝ))
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) (P.trainingCoordinateLaw k) := measurePreserving_fst
  exact integrable_trueDesignResidualPrefix_pow P hbound _ hz
    (fun i j => (measurable_pi_apply (i,j)).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd)
    (hp.quasiMeasurePreserving.ae (trainingCoordinates_unit_ae P hbound)) r

/-- Fixed-clock factor-four maximal second moment under genuine training samples. -/
theorem trueDesignPrefix_secondMoment (P : Instance n) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1)
    (p : Equiv.Perm (Fin n)) {z : ℝ} (hz : 0≤z) (u : Fin n → ℝ) (horder : Instance.HasArrivalOrder u p) :
    (∫ a, P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u ^ 2
      ∂P.trainingCoordinateLaw k)≤4*P.unstoppedPremium 1 z u/(k:ℝ) := by
  let θ := P.continuationAtArrival 1 z (fun _ => 0) u
  have hθ : ∀ i,0≤θ i := fun i => P.continuationAtArrival_nonnegative (P.integrable_maximum_of_bounded hbound) zero_le_one hz _ u i
  have hS := fixedPremiumProcess_martingale (k:=k) P hbound (chronologicalSampleOrder p) θ hθ
  have hI := integrable_runningMaximum_pow (martingale_abs_submartingale hS).stronglyAdapted
    (fun _ _ => abs_nonneg _) (by positivity : 0≤(n*k:ℕ)*(k:ℝ)⁻¹)
    (fixedPremiumProcess_bounded P hbound (chronologicalSampleOrder p) θ hθ) 2 (n*k)
  apply (integral_mono (trueDesignPrefix_integrable_pow P hbound hz u 2) hI ?_).trans
    (fixedPremiumProcess_maximum_secondMoment P hbound (chronologicalSampleOrder p) θ hθ)
  intro a
  apply pow_le_pow_left₀ (prefixEnvelope_nonnegative _ _)
  change P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u≤_
  rw [trueDesign_residualPrefix_eq]
  exact fixedPremium_prefix_le_maximum P p u horder θ a

/-- Mean-square error of the reoptimized empirical scalar value, with the
true premium mean as its variance budget. -/
theorem empiricalScalarValue_meanSquare_trueDesign (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {z : ℝ} (hz : 0≤z) :
    (∫ a : (Fin n × Fin k) → ℝ,
      (optimalScalarValue (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z-optimalScalarValue P 1 z)^2
      ∂P.trainingCoordinateLaw k)≤4*(optimalScalarValue P 1 z-z)/(k:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hbound
  have hJoint := trueDesignPrefix_joint_integrable_pow (k := k) P hbound hz 2
  have hLeft : Integrable (fun a : (Fin n × Fin k) → ℝ =>
      (optimalScalarValue (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z-optimalScalarValue P 1 z)^2)
      (P.trainingCoordinateLaw k) := by
    have h1 := empiricalScalarValue_integrable_pow (k := k) P hbound hz 1
    have h2 := empiricalScalarValue_integrable_pow (k := k) P hbound hz 2
    simp only [pow_one] at h1
    have he (a : (Fin n × Fin k) → ℝ) :
        (optimalScalarValue (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z-optimalScalarValue P 1 z)^2=
        optimalScalarValue (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z^2-
          (2*optimalScalarValue P 1 z)*optimalScalarValue (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z+
          (optimalScalarValue P 1 z)^2 := by ring
    simp_rw [he]
    exact (h2.sub (h1.const_mul _)).add (integrable_const _)
  have hJensen := integral_mono_ae hLeft hJoint.integral_prod_left (by
    filter_upwards [trainingCoordinates_unit_ae (k := k) P hbound] with a ha
    let Q := totalEmpiricalInstance (reservoirCoordinates.symm a)
    have hXi1 := integrable_trueDesignResidualPrefix_pow P hbound (Instance.clocksLaw n) hz
      (y := fun _ => reservoirCoordinates.symm a) (u := id) (fun _ _ => measurable_const)
      (fun i => measurable_pi_apply i) (Filter.Eventually.of_forall (fun _ => ha)) 1
    have hXi2 := integrable_trueDesignResidualPrefix_pow P hbound (Instance.clocksLaw n) hz
      (y := fun _ => reservoirCoordinates.symm a) (u := id) (fun _ _ => measurable_const)
      (fun i => measurable_pi_apply i) (Filter.Eventually.of_forall (fun _ => ha)) 2
    simp only [pow_one] at hXi1
    have hc := P.abs_value_difference_le_residualPrefix Q hP (totalEmpiricalInstance_integrable _) (by norm_num : (0:ℝ)<1) hz
    rw [abs_sub_comm] at hc
    have hJ := (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans
      ((by simpa only [Instance.expectedResidualPrefixEnvelope,Q,id_eq] using
        ProphetSecretary.Reach.sq_integral_le_integral_sq (Instance.clocksLaw n) hXi1 hXi2))
    simpa only [sq_abs,Q] using hJ)
  have hXiClock : Integrable (fun u => ∫ a,
      P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm a)) 1 z u^2
      ∂P.trainingCoordinateLaw k) (Instance.clocksLaw n) := by
    simpa only [Function.comp_def,Prod.swap] using hJoint.swap.integral_prod_left
  have hU : Integrable (P.unstoppedPremium 1 z) (Instance.clocksLaw n) := by
    simpa only [pow_one] using P.integrable_unstoppedPremium_pow hP (by norm_num : (0:ℝ)<1) hz 1
  have hMoment := integral_mono_ae hXiClock ((hU.const_mul 4).div_const (k:ℝ)) (by
    filter_upwards [Instance.clocks_pairwise_distinct (n := n)] with u hu
    obtain ⟨p,hp⟩ := Instance.exists_arrivalOrder hu
    exact trueDesignPrefix_secondMoment P hbound p hz u hp)
  rw [integral_div,integral_const_mul,P.integral_unstoppedPremium hP (by norm_num : (0:ℝ)<1) hz] at hMoment
  exact hJensen.trans ((integral_integral_swap hJoint).trans_le hMoment)

end ProphetSecretary.Model
