import ProphetSecretary.Statistics.TrueDesignIncrementMoments
import ProphetSecretary.Statistics.EmpiricalUniformEnvelope

/-!
# Uniform true-design prefix envelopes

A continuous dyadic envelope controls every coefficient on one common
training-and-clocks outcome. True-design endpoint moments and normalized
premium-slope increments give a second-moment bound proportional to the
state's scalar value, with an explicit interval-dependent constant.
-/

set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Model
open ProphetSecretary.Statistics
variable {n k : ℕ} [NeZero k]

lemma trueDesignPrefix_joint_secondMoment (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {z : ℝ} (hz : 0≤z) :
    (∫ v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)),
      P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z v.2^2
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤4*(optimalScalarValue P 1 z-z)/(k:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hbound
  have hI := trueDesignPrefix_joint_integrable_pow (k:=k) P hbound hz 2
  rw [integral_prod_symm _ hI]
  have hL := hI.swap.integral_prod_left
  have hU : Integrable (P.unstoppedPremium 1 z) (Instance.clocksLaw n) := by
    simpa only [pow_one] using P.integrable_unstoppedPremium_pow hP (by norm_num : (0:ℝ)<1) hz 1
  have h := integral_mono_ae hL ((hU.const_mul 4).div_const (k:ℝ)) (by
    filter_upwards [Instance.clocks_pairwise_distinct (n:=n)] with u hu
    obtain ⟨p,hp⟩ := Instance.exists_arrivalOrder hu
    simpa only [Function.comp_def,Prod.swap] using trueDesignPrefix_secondMoment P hbound p hz u hp)
  rw [integral_div,integral_const_mul,P.integral_unstoppedPremium hP (by norm_num : (0:ℝ)<1) hz] at h
  exact h

noncomputable def Instance.trueDesignIntervalEnvelope (P : Instance n) (k : ℕ) [NeZero k]
    (lo hi : ℝ) (v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) (t : ℝ) : ℝ :=
  P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1
    (max 0 (lo+(hi-lo)*t)) v.2

noncomputable def Instance.trueDesignUniformPrefixEnvelope (P : Instance n) (k : ℕ) [NeZero k]
    (lo hi : ℝ) : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ :=
  ProphetSecretary.Analysis.dyadicSupremum (P.trueDesignIntervalEnvelope k lo hi)

lemma Instance.measurable_trueDesignIntervalEnvelope (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (lo hi t : ℝ) :
    Measurable (fun v => P.trueDesignIntervalEnvelope k lo hi v t) :=
  measurable_trueDesignResidualPrefix P hP (le_max_left _ _)
    (y := fun v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) => reservoirCoordinates.symm v.1) (u := Prod.snd)
    (fun i j => (measurable_pi_apply (i,j)).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd)

lemma Instance.continuous_trueDesignIntervalEnvelope (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (lo hi : ℝ)
    (v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) :
    Continuous (P.trueDesignIntervalEnvelope k lo hi v) :=
  (P.continuous_clampedResidualPrefixEnvelope _ hP (totalEmpiricalInstance_integrable _) v.2).comp
    (continuous_const.add (continuous_const.mul continuous_id))

lemma Instance.trueDesignIntervalEnvelope_bounded (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (lo hi : ℝ) :
    ∀ᵐ v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      ∀ t : ℝ,|P.trueDesignIntervalEnvelope k lo hi v t|≤n := by
  have hp : MeasurePreserving (Prod.fst : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ((Fin n × Fin k) → ℝ))
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) (P.trainingCoordinateLaw k) := measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae (trainingCoordinates_unit_ae P hbound)] with v hv
  intro t
  rw [abs_of_nonneg (show 0≤P.trueDesignIntervalEnvelope k lo hi v t from prefixEnvelope_nonnegative _ _)]
  exact trueDesignResidualPrefix_le_card P hbound _ hv (le_max_left _ _) _

lemma Instance.trueDesignIntervalEnvelope_increment_moment (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (lo hi s t : ℝ) :
    (∫ v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)),
      |P.trueDesignIntervalEnvelope k lo hi v s-P.trueDesignIntervalEnvelope k lo hi v t|^2
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤
      (4/(k:ℝ)*|hi-lo|^2)*|t-s|^2 := by
  have hInc {z z' : ℝ} (hz : 0≤z) (hz' : 0≤z') :
      (∫ v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)),
        |P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z v.2-
          P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z' v.2|^2
        ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤4/(k:ℝ)*|z'-z|^2 := by
    apply increment_moment_bound_of_ordered (by decide : 0<2) _ (s:=z) (t:=z') (hs:=hz) (ht:=hz')
    intro a b ha hab
    simpa only [sq_abs] using trueDesignPrefix_joint_increment_secondMoment P hbound ha hab
  have h := hInc (le_max_left (0:ℝ) (lo+(hi-lo)*s)) (le_max_left (0:ℝ) (lo+(hi-lo)*t))
  have hd : |max 0 (lo+(hi-lo)*t)-max 0 (lo+(hi-lo)*s)|≤|hi-lo| * |t-s| := by
    have hm := abs_max_sub_max_le_abs (lo+(hi-lo)*t) (lo+(hi-lo)*s) (0:ℝ)
    calc
      _ ≤ |(lo+(hi-lo)*t)-(lo+(hi-lo)*s)| := by simpa only [max_comm] using hm
      _ = _ := by rw [← abs_mul]; congr 1; ring
  exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by positivity)).trans_eq (by rw [mul_pow]; ring))

/-- The common scalar envelope has an explicit second-moment bound. -/
theorem Instance.trueDesignUniformPrefixEnvelope_secondMoment (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo hi : ℝ} (hlo : 0≤lo) (hlohi : lo≤hi) :
    Integrable (fun v => P.trueDesignUniformPrefixEnvelope k lo hi v^2)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ v,P.trueDesignUniformPrefixEnvelope k lo hi v^2
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤
      18*(4*(optimalScalarValue P 1 lo-lo)/(k:ℝ)+4*(optimalScalarValue P 1 hi-hi)/(k:ℝ)+4/(k:ℝ)*(hi-lo)^2) := by
  have hP := P.integrable_maximum_of_bounded hbound
  have h := ProphetSecretary.Analysis.continuous_dyadic_chaining
    ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))
    (P.measurable_trueDesignIntervalEnvelope hP lo hi) (Nat.cast_nonneg n)
    (by positivity : 0≤4/(k:ℝ)*|hi-lo|^2)
    ((P.trueDesignIntervalEnvelope_bounded (k:=k) hbound lo hi).mono (fun _ hv t _ => hv t))
    (Filter.Eventually.of_forall (fun v => (P.continuous_trueDesignIntervalEnvelope hP lo hi v).continuousOn))
    2 (by decide) (fun s _ t _ => by simpa only [abs_sub_comm s t] using P.trueDesignIntervalEnvelope_increment_moment hbound lo hi s t)
  have he0 : (∫ v,|P.trueDesignIntervalEnvelope k lo hi v 0|^2 ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤4*(optimalScalarValue P 1 lo-lo)/(k:ℝ) := by
    simpa only [Instance.trueDesignIntervalEnvelope,mul_zero,add_zero,max_eq_right hlo,sq_abs] using trueDesignPrefix_joint_secondMoment P hbound hlo
  have he1 : (∫ v,|P.trueDesignIntervalEnvelope k lo hi v 1|^2 ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤4*(optimalScalarValue P 1 hi-hi)/(k:ℝ) := by
    have he : lo+(hi-lo)*1=hi := by ring
    simpa only [Instance.trueDesignIntervalEnvelope,he,max_eq_right (hlo.trans hlohi),sq_abs] using trueDesignPrefix_joint_secondMoment P hbound (hlo.trans hlohi)
  refine ⟨h.2.2.1,?_⟩
  rw [ProphetSecretary.Analysis.dyadicChainingConstant_two,sq_abs] at h
  exact h.2.2.2.trans (by gcongr)

/-- Every interval coefficient, including a data-selected one, is dominated
on the same probability-one event. -/
theorem Instance.trueDesignUniformPrefixEnvelope_dominates (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo hi : ℝ} (hlo : 0≤lo) (hlohi : lo≤hi) :
    ∀ᵐ v : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      ∀ z∈Icc lo hi,P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z v.2≤
        P.trueDesignUniformPrefixEnvelope k lo hi v := by
  have hP := P.integrable_maximum_of_bounded hbound
  filter_upwards [P.trueDesignIntervalEnvelope_bounded (k:=k) hbound lo hi] with v hv
  intro z hz
  obtain ⟨t,ht,he⟩ := exists_unitInterval_affine hlohi hz
  have hSup := ProphetSecretary.Analysis.dyadicSupremum_eq_intervalSup (Nat.cast_nonneg n) v
    (fun s _ => hv s) (P.continuous_trueDesignIntervalEnvelope hP lo hi v).continuousOn
  have hB : BddAbove {y : ℝ | ∃ s∈Icc (0:ℝ) 1,y=|P.trueDesignIntervalEnvelope k lo hi v s|} :=
    ⟨n,by rintro y ⟨s,_,rfl⟩; exact hv s⟩
  have h := le_csSup hB (show |P.trueDesignIntervalEnvelope k lo hi v t|∈
      {y : ℝ | ∃ s∈Icc (0:ℝ) 1,y=|P.trueDesignIntervalEnvelope k lo hi v s|} from ⟨t,ht,rfl⟩)
  rw [← hSup] at h
  simpa only [Instance.trueDesignUniformPrefixEnvelope,Instance.trueDesignIntervalEnvelope,he,max_eq_right (hlo.trans hz.1),
    abs_of_nonneg (show 0≤P.residualPrefixEnvelope (totalEmpiricalInstance (reservoirCoordinates.symm v.1)) 1 z v.2 from prefixEnvelope_nonnegative _ _)] using h

/-- Value-localized uniform second moment with no additive inverse-square term. -/
theorem Instance.trueDesignUniformPrefixEnvelope_two_localized (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo hi u a : ℝ}
    (hlo : 0≤lo) (hlohi : lo≤hi) (hhi : 0<hi) (hu0 : 0≤u) (hu1 : u≤1)
    (hValue : optimalScalarValue P 1 (hi*u)≤a) :
    (∫ v,P.trueDesignUniformPrefixEnvelope k (lo*u) (hi*u) v^2
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤
      (18*(8+4*(hi-lo)^2/hi))*a/(k:ℝ) := by
  have hP := P.integrable_maximum_of_bounded hbound
  have hV0 := (optimalScalarValue_mono P hP zero_le_one (mul_nonneg hlo hu0) le_rfl
    (mul_le_mul_of_nonneg_right hlohi hu0)).trans hValue
  have hWait := (durationWeight_le_optimalScalarValue P hP zero_le_one (mul_nonneg hhi.le hu0)).trans hValue
  have huu : u^2≤a/hi := by
    have huA : u≤a/hi := (le_div_iff₀ hhi).mpr (by nlinarith)
    have huSq : u^2≤u := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
    exact huSq.trans huA
  have h := (P.trueDesignUniformPrefixEnvelope_secondMoment (k:=k) hbound (mul_nonneg hlo hu0)
    (mul_le_mul_of_nonneg_right hlohi hu0)).2
  have hB : (hi*u-lo*u)^2≤(hi-lo)^2*(a/hi) := by
    rw [← sub_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left huu (sq_nonneg _)
  apply h.trans
  have hB' : (hi*u-lo*u)^2≤((hi-lo)^2/hi)*a := hB.trans_eq (by ring)
  have h0 := mul_nonneg hlo hu0
  have h1 := mul_nonneg hhi.le hu0
  have hAlgebra : 18*(4*(optimalScalarValue P 1 (lo*u)-lo*u)/(k:ℝ)+
      4*(optimalScalarValue P 1 (hi*u)-hi*u)/(k:ℝ)+4/(k:ℝ)*(hi*u-lo*u)^2)=
      (18*(4*(optimalScalarValue P 1 (lo*u)-lo*u)+4*(optimalScalarValue P 1 (hi*u)-hi*u)+4*(hi*u-lo*u)^2))/(k:ℝ) := by ring
  rw [hAlgebra]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hB'' : 4*(hi*u-lo*u)^2≤(4*(hi-lo)^2/hi)*a := by
    have hh := mul_le_mul_of_nonneg_left hB' (by norm_num : (0:ℝ)≤4)
    exact hh.trans_eq (by ring)
  have hExpanded : 18*(8+4*(hi-lo)^2/hi)*a=18*(8*a+(4*(hi-lo)^2/hi)*a) := by ring
  rw [hExpanded]
  linarith

end ProphetSecretary.Model
