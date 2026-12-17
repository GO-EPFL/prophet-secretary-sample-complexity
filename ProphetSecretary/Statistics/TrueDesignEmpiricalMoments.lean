import ProphetSecretary.Statistics.TrueDesignEmpiricalProcess
import ProphetSecretary.Probability.FourthMoment

/-!
# Fixed-clock second moments for true-design empirical residuals

The complete centered sample sum has variance at most the true premium
sum divided by the number of samples. Finite Doob then gives the factor
four for every chronological prefix.
-/

set_option maxHeartbeats 900000

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n k : ℕ} [NeZero k]

omit [NeZero k] in
lemma fixedPremiumProcess_terminal (P : Instance n) (e : Fin (n*k) ≃ Fin n × Fin k)
    (θ : Fin n → ℝ) (a : (Fin n × Fin k) → ℝ) :
    fixedPremiumProcess P e θ (n*k) a=∑ q : Fin n × Fin k,P.empiricalPremiumJump k q.1 (θ q.1) (a q) := by
  unfold fixedPremiumProcess
  rw [Nat.min_self]
  calc
    _ = ∑ j : Fin (n*k), fixedPremiumJump P e θ j.val a := (Fin.sum_univ_eq_sum_range (fun r => fixedPremiumJump P e θ r a) (n*k)).symm
    _ = ∑ j : Fin (n*k), P.empiricalPremiumJump k (e j).1 (θ (e j).1) (a (e j)) := Finset.sum_congr rfl (fun j _ => by rw [fixedPremiumJump,dif_pos j.is_lt])
    _ = _ := e.sum_comp (fun q => P.empiricalPremiumJump k q.1 (θ q.1) (a q))

lemma fixedPremiumProcess_terminal_secondMoment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i,x≤1) (e : Fin (n*k) ≃ Fin n × Fin k)
    (θ : Fin n → ℝ) (hθ : ∀ i,0≤θ i) :
    (∫ a, fixedPremiumProcess P e θ (n*k) a ^ 2 ∂P.trainingCoordinateLaw k)≤
      (∑ i, positivePremium (P.law i) 1 (θ i))/(k:ℝ) := by
  let μ := P.trainingCoordinateLaw k
  let X := fun (q : Fin n × Fin k) (a : (Fin n × Fin k) → ℝ) => P.empiricalPremiumJump k q.1 (θ q.1) (a q)
  have hUni (q : Fin n × Fin k) : Measurable (P.empiricalPremiumJump k q.1 (θ q.1)) := by
    have h := P.measurable_empiricalPremiumJump_product q.1 (hbound q.1) k
      (measurable_const : Measurable fun _ : Unit => θ q.1)
    exact h.comp ((measurable_const : Measurable fun _ : ℝ => ()).prodMk measurable_id)
  have hX (q) : Measurable (X q) := (hUni q).comp (measurable_pi_apply q)
  have hInd : iIndepFun X μ := iIndepFun_pi (fun q => (hUni q).aemeasurable)
  have hk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k from Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))
  have hb (q) : ∀ᵐ a ∂μ, |X q a|≤1 := by
    have hData := (measurePreserving_eval (fun q : Fin n × Fin k => P.law q.1) q).quasiMeasurePreserving.ae
      ((P.nonnegative q.1).and (hbound q.1))
    filter_upwards [hData] with a ha
    exact (P.empiricalPremiumJump_abs_le_unit q.1 (hbound q.1) k (hθ q.1) ha.1 ha.2).trans
      (by simpa only [inv_eq_one_div,one_div_one] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hk))
  have hMap (q : Fin n × Fin k) (r : ℕ) :
      (∫ a, X q a ^ r ∂μ)=∫ x, P.empiricalPremiumJump k q.1 (θ q.1) x ^ r ∂P.law q.1 := by
    have hp : MeasurePreserving (fun a : (Fin n × Fin k) → ℝ => a q) μ (P.law q.1) := measurePreserving_eval (fun q : Fin n × Fin k => P.law q.1) q
    have he := integral_map (μ := μ) hp.measurable.aemeasurable ((hUni q).pow_const r).aestronglyMeasurable
    rw [hp.map_eq] at he
    exact he.symm
  have hm (q : Fin n × Fin k) : (∫ a,X q a ∂μ)=0 := by
    have h := hMap q 1
    simpa only [pow_one,(P.empiricalPremiumJump_moments q.1 (hbound q.1) (hθ q.1) k).1] using h
  have h2 (q : Fin n × Fin k) : (∫ a,X q a ^ 2 ∂μ)≤positivePremium (P.law q.1) 1 (θ q.1)/(k:ℝ)^2 := by
    rw [hMap]
    exact (P.empiricalPremiumJump_moments q.1 (hbound q.1) (hθ q.1) k).2.1
  have h4 (q : Fin n × Fin k) : (∫ a,X q a ^ 4 ∂μ)≤positivePremium (P.law q.1) 1 (θ q.1)/(k:ℝ)^2 := by
    apply le_trans _ (h2 q)
    apply integral_mono_ae (integrable_pow_of_bound (hX q) (by norm_num) (hb q) 4)
      (integrable_pow_of_bound (hX q) (by norm_num) (hb q) 2)
    filter_upwards [hb q] with a ha
    have h := mul_nonneg (sq_nonneg (X q a)) (sub_nonneg.mpr (show X q a ^ 2≤1 by have h := abs_le.mp ha; nlinarith))
    nlinarith only [h]
  have hMom := (centered_sum_moment_bounds Finset.univ X
    (fun q : Fin n × Fin k => positivePremium (P.law q.1) 1 (θ q.1)/(k:ℝ)^2)
    hX hInd hb hm (fun _ => div_nonneg (positivePremium_nonnegative _ _ _) (sq_nonneg _)) h2 h4).1
  simp_rw [fixedPremiumProcess_terminal]
  apply hMom.trans_eq
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_div]
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  field_simp

/-- The actual maximum over all revealed prefixes satisfies Doob's
second-moment bound with deterministic true premium budget. -/
theorem fixedPremiumProcess_maximum_secondMoment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i,x≤1) (e : Fin (n*k) ≃ Fin n × Fin k)
    (θ : Fin n → ℝ) (hθ : ∀ i,0≤θ i) :
    (∫ a, runningMaximum (fun r => |fixedPremiumProcess P e θ r a|) (n*k)^2 ∂P.trainingCoordinateLaw k)≤
      4*(∑ i,positivePremium (P.law i) 1 (θ i))/(k:ℝ) := by
  have hM := fixedPremiumProcess_martingale P hbound e θ hθ
  exact (martingale_runningAbsMaximum_square_le hM (by positivity)
    (fixedPremiumProcess_bounded P hbound e θ hθ) (n*k)).trans
      ((mul_le_mul_of_nonneg_left (fixedPremiumProcess_terminal_secondMoment P hbound e θ hθ) (by norm_num)).trans_eq (by ring))

end ProphetSecretary.Model
