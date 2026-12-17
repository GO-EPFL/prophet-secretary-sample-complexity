import ProphetSecretary.Statistics.TrueDesignPrefixBridge
import ProphetSecretary.Model.ValueTransform

/-!
# Prefix moments of independent bounded sample functions

Coordinatewise pushforward reduces arbitrary deterministic functions in
`[0,1]` to zero-threshold premiums of a bounded independent instance.
-/

set_option maxHeartbeats 900000

open MeasureTheory
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability
variable {n k : ℕ} [NeZero k]

noncomputable def centeredFunctionRow (P : Instance n) (f : Fin n → ℝ → ℝ)
    (a : (Fin n × Fin k) → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin k,(k:ℝ)⁻¹*(f i (a (i,j))-∫ x,f i x ∂P.law i)

omit [NeZero k] in
lemma measurable_centeredFunctionPrefix (P : Instance n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ i,Measurable (f i)) (u : Fin n → ℝ) :
    Measurable (fun a : (Fin n × Fin k) → ℝ => prefixEnvelope u (centeredFunctionRow P f a)) :=
  measurable_prefixEnvelope (fun _ => measurable_const)
    (fun i => Finset.measurable_sum _ (fun j _ => (((hf i).comp (measurable_pi_apply (i,j))).sub measurable_const).const_mul _))

lemma centeredFunctionPrefix_le_card (P : Instance n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ i,Measurable (f i)) (hb : ∀ i x,0≤f i x ∧ f i x≤1)
    (u : Fin n → ℝ) (a : (Fin n × Fin k) → ℝ) :
    prefixEnvelope u (centeredFunctionRow P f a)≤n := by
  apply (prefixEnvelope_le_sum_abs _ _).trans
  have hk : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  have hMean (i : Fin n) : 0≤∫ x,f i x ∂P.law i ∧ (∫ x,f i x ∂P.law i)≤1 := by
    exact ⟨(bounded_centered_moments (hf i) (Filter.Eventually.of_forall (hb i))).1,
      (bounded_centered_moments (hf i) (Filter.Eventually.of_forall (hb i))).2.1⟩
  calc
    _ ≤ ∑ _i : Fin n,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j : Fin k,(k:ℝ)⁻¹ := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
          have h : |f i (a (i,j))-∫ x,f i x ∂P.law i|≤1 := by
            rw [abs_le]
            constructor <;> linarith [(hb i (a (i,j))).1,(hb i (a (i,j))).2,(hMean i).1,(hMean i).2]
          exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _))
        _ = 1 := by simp [hk]
    _ = n := by simp

lemma centeredFunctionPrefix_integrable_pow (P : Instance n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ i,Measurable (f i)) (hb : ∀ i x,0≤f i x ∧ f i x≤1)
    (u : Fin n → ℝ) (r : ℕ) :
    Integrable (fun a : (Fin n × Fin k) → ℝ => prefixEnvelope u (centeredFunctionRow P f a)^r)
      (P.trainingCoordinateLaw k) := by
  apply Integrable.of_bound ((measurable_centeredFunctionPrefix P hf u).pow_const r).aestronglyMeasurable ((n:ℝ)^r)
  exact Filter.Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (prefixEnvelope_nonnegative _ _) r)]
    exact pow_le_pow_left₀ (prefixEnvelope_nonnegative _ _) (centeredFunctionPrefix_le_card P hf hb u a) r

/-- Conditional on any strictly ordered clock vector, the complete prefix
maximum has variance budget four times the sum of means divided by `k`. -/
theorem centeredFunctionPrefix_secondMoment (P : Instance n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ i,Measurable (f i)) (hb : ∀ i x,0≤f i x ∧ f i x≤1)
    (u : Fin n → ℝ) (p : Equiv.Perm (Fin n)) (horder : Instance.HasArrivalOrder u p) :
    (∫ a, prefixEnvelope u (centeredFunctionRow (k:=k) P f a)^2 ∂P.trainingCoordinateLaw k)≤
      4*(∑ i,∫ x,f i x ∂P.law i)/(k:ℝ) := by
  let Q := P.mapValues f hf (fun i => Filter.Eventually.of_forall (fun x => (hb i x).1))
  have hQb : ∀ i,∀ᵐ x ∂Q.law i,x≤1 := by
    intro i
    exact (ae_map_iff (hf i).aemeasurable measurableSet_Iic).mpr (Filter.Eventually.of_forall (fun x => (hb i x).2))
  let T : ((Fin n × Fin k) → ℝ) → ((Fin n × Fin k) → ℝ) := fun a q => f q.1 (a q)
  have hp : MeasurePreserving T (P.trainingCoordinateLaw k) (Q.trainingCoordinateLaw k) := by
    refine ⟨measurable_pi_lambda _ (fun q => (hf q.1).comp (measurable_pi_apply q)),?_⟩
    exact Measure.pi_map_pi (fun q : Fin n × Fin k => (hf q.1).aemeasurable)
  have hMean (i : Fin n) : positivePremium (Q.law i) 1 0=∫ x,f i x ∂P.law i := by
    have hi : Measurable (fun x : ℝ => max (1*x-0) 0) := by fun_prop
    change (∫ x,max (1*x-0) 0 ∂(P.law i).map (f i))=_
    rw [integral_map (hf i).aemeasurable hi.aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp only [one_mul,sub_zero,max_eq_left (hb i x).1]
  have hRow (a : (Fin n × Fin k) → ℝ) : fixedPremiumRow Q (fun _ => 0) (T a)=centeredFunctionRow P f a := by
    funext i
    unfold fixedPremiumRow centeredFunctionRow
    apply Finset.sum_congr rfl
    intro j _
    change (k:ℝ)⁻¹*(max (max 0 (f i (a (i,j)))-0) 0-positivePremium (Q.law i) 1 0)=_
    rw [max_eq_right (hb i _).1,sub_zero,max_eq_left (hb i _).1,hMean]
  have hMeas : Measurable (fun a : (Fin n × Fin k) → ℝ => prefixEnvelope u (fixedPremiumRow Q (fun _ => 0) a)) := by
    apply measurable_prefixEnvelope (u := fun _ => u) (ξ := fun a => fixedPremiumRow Q (fun _ => 0) a) (fun _ => measurable_const)
    intro i
    apply Finset.measurable_sum
    intro j _
    have h := Q.measurable_empiricalPremiumJump_product i (hQb i) k
      (measurable_const : Measurable fun _ : Unit => (0:ℝ))
    exact h.comp ((measurable_const : Measurable fun _ : (Fin n × Fin k) → ℝ => ()).prodMk (measurable_pi_apply (i,j)))
  let e := chronologicalSampleOrder (k:=k) p
  have hM := fixedPremiumProcess_martingale Q hQb e (fun _ => 0) (fun _ => le_rfl)
  have hI := integrable_runningMaximum_pow (martingale_abs_submartingale hM).stronglyAdapted
    (fun _ _ => abs_nonneg _) (by positivity : 0≤(n*k:ℕ)*(k:ℝ)⁻¹)
    (fixedPremiumProcess_bounded Q hQb e (fun _ => 0) (fun _ => le_rfl)) 2 (n*k)
  have hDom (a : (Fin n × Fin k) → ℝ) :
      prefixEnvelope u (fixedPremiumRow Q (fun _ => 0) a)^2≤
        runningMaximum (fun r => |fixedPremiumProcess Q e (fun _ => 0) r a|) (n*k)^2 :=
    pow_le_pow_left₀ (prefixEnvelope_nonnegative _ _) (fixedPremium_prefix_le_maximum Q p u horder _ a) 2
  have hXiI := hI.mono' (hMeas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall (fun a => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (prefixEnvelope u (fixedPremiumRow Q (fun _ => 0) a)))]
    exact hDom a))
  calc
    _ = ∫ a,prefixEnvelope u (fixedPremiumRow Q (fun _ => 0) a)^2 ∂Q.trainingCoordinateLaw k := by
      have hMap := integral_map (μ := P.trainingCoordinateLaw k) hp.measurable.aemeasurable ((hMeas.pow_const 2).aestronglyMeasurable)
      rw [hp.map_eq] at hMap
      have he : (fun a => prefixEnvelope u (fixedPremiumRow Q (fun _ => 0) (T a))^2)=
          (fun a => prefixEnvelope u (centeredFunctionRow P f a)^2) := by funext a; rw [hRow]
      rw [he] at hMap
      exact hMap.symm
    _ ≤ ∫ a,runningMaximum (fun r => |fixedPremiumProcess Q e (fun _ => 0) r a|) (n*k)^2 ∂Q.trainingCoordinateLaw k := integral_mono hXiI hI hDom
    _ ≤ 4*(∑ i,positivePremium (Q.law i) 1 0)/(k:ℝ) := fixedPremiumProcess_maximum_secondMoment Q hQb e _ (fun _ => le_rfl)
    _ = _ := by simp only [hMean]

end ProphetSecretary.Statistics
