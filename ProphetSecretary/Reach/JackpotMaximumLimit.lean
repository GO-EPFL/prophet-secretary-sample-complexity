import ProphetSecretary.Reach.RobustFinite
import Mathlib.Probability.HasLaw

/-! # Expected maximum in the rare-jackpot experiment -/
open MeasureTheory Set Filter
open scoped Classical BigOperators Topology
namespace ProphetSecretary.Model.MultiJackpot
variable {n N : ℕ}

lemma appendJackpots_expectedMaximum_upper (P : Instance n) (N : ℕ) (p : unitInterval)
    {H A : ℝ} (hH : 0≤H) (hA : 0≤A) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤H) :
    (P.appendJackpots N p A hA).expectedMaximum≤P.expectedMaximum+A*N*(p:ℝ) := by
  let C := couplingLaw P N p (Measure.dirac ())
  have hp := jackpotWorld_measurePreserving P N p (Measure.dirac ()) A hA
  have hpv : MeasurePreserving (fun z : CouplingWorld n N Unit => (jackpotWorld A z).1) C
      (P.appendJackpots N p A hA).valuesLaw := measurePreserving_fst.comp hp
  have hx : MeasurePreserving (fun z : CouplingWorld n N Unit => z.2.1) C P.valuesLaw :=
    measurePreserving_fst.comp measurePreserving_snd
  have hP := P.integrable_maximum_of_bounded hbound
  have hJ := P.appendJackpots_integrable_maximum N p hA hH hbound
  have hiM : Integrable (fun z : CouplingWorld n N Unit => Instance.maximum z.2.1) C :=
    hx.integrable_comp_of_integrable hP
  have hiB := coupled_integrable_bitCount P N p (Measure.dirac ())
  have hPoint (b : Fin N → Bool) (x : Fin n → ℝ) :
      Instance.maximum (jackpotValues A b x)≤Instance.maximum x+A*bitCount b := by
    have hb0 (i : Fin N) : 0≤bit b i := by unfold bit; split_ifs <;> norm_num
    have hSum : 0≤bitCount b := Finset.sum_nonneg (fun i _ => hb0 i)
    apply Instance.maximum_le _ (add_nonneg (Instance.maximum_nonnegative x) (mul_nonneg hA hSum))
    intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [jackpotValues,Fin.addCases_left]
      exact (Instance.le_maximum x j).trans (le_add_of_nonneg_right (mul_nonneg hA hSum))
    | right j =>
      simp only [jackpotValues,Fin.addCases_right]
      by_cases hj : b j=true
      · rw [if_pos hj]
        have hOne : 1≤bitCount b := by
          have hs := Finset.single_le_sum (fun i (_hi : i∈Finset.univ) => hb0 i) (Finset.mem_univ j)
          simpa only [bitCount,bit,hj,ite_true] using hs
        have ha := mul_le_mul_of_nonneg_left hOne hA
        nlinarith only [ha,Instance.maximum_nonnegative x]
      · rw [if_neg hj]
        exact add_nonneg (Instance.maximum_nonnegative x) (mul_nonneg hA hSum)
  have hmain := integral_mono (hpv.integrable_comp_of_integrable hJ) (hiM.add (hiB.const_mul A))
    (fun z => hPoint z.1 z.2.1)
  simp only [Pi.add_apply,Function.comp_apply] at hmain
  rw [integral_add hiM (hiB.const_mul A),integral_const_mul,coupled_integral_bitCount] at hmain
  have hjack : (∫ z : CouplingWorld n N Unit,Instance.maximum (jackpotWorld A z).1 ∂C)=
      (P.appendJackpots N p A hA).expectedMaximum :=
    hpv.hasLaw.integral_comp Instance.measurable_maximum.aestronglyMeasurable
  have hbase : (∫ z : CouplingWorld n N Unit,Instance.maximum z.2.1 ∂C)=P.expectedMaximum :=
    hx.hasLaw.integral_comp Instance.measurable_maximum.aestronglyMeasurable
  rw [hjack,hbase] at hmain
  exact hmain.trans_eq (by change P.expectedMaximum+A*((N:ℝ)*(p:ℝ))=_; ring)

/-- The benchmark convergence in `lem:jackpot-comparison`, with a uniform
linear error before passing to the rare-event limit. -/
theorem rareJackpot_expectedMaximum_error (P : Instance n) (hN : 0<N)
    {H β : ℝ} (hH : 0≤H) (hβ : 0<β) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (p : unitInterval) (hp : 0<(p:ℝ)) :
    let A := β/((N:ℝ)*(p:ℝ))
    let hA : 0≤A := div_nonneg hβ.le (mul_nonneg (Nat.cast_nonneg N) p.2.1)
    |(P.appendJackpots N p A hA).expectedMaximum-(P.expectedMaximum+β)|≤(H+β)*(N:ℝ)*(p:ℝ) := by
  let A := β/((N:ℝ)*(p:ℝ))
  have hA : 0≤A := div_nonneg hβ.le (mul_nonneg (Nat.cast_nonneg N) p.2.1)
  have hNr : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd : A*(N:ℝ)*(p:ℝ)=β := by dsimp only [A]; field_simp [hNr,hp.ne']
  have hPair : A*(N:ℝ)^2*(p:ℝ)^2=β*(N:ℝ)*(p:ℝ) := by
    dsimp only [A]
    field_simp [hNr,hp.ne']
  have hLo := appendJackpots_expectedMaximum_lower P N p hH hA hbound
  have hHi := appendJackpots_expectedMaximum_upper P N p hH hA hbound
  rw [hd,hPair] at hLo
  rw [hd] at hHi
  apply abs_le.mpr
  constructor
  · nlinarith only [hLo]
  · have h0 : 0≤(H+β)*(N:ℝ)*(p:ℝ) :=
      mul_nonneg (mul_nonneg (add_nonneg hH hβ.le) (Nat.cast_nonneg N)) hp.le
    linarith only [hHi,h0]

/-- With `N` and the total jackpot expectation fixed, the augmented expected
maximum tends to the original expected maximum plus that expectation. -/
theorem rareJackpot_expectedMaximum_tendsto (P : Instance n) (hN : 0<N)
    {H β : ℝ} (hH : 0≤H) (hβ : 0<β) (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤H) :
    Tendsto (fun p : unitInterval => (P.appendJackpots N p (β/((N:ℝ)*(p:ℝ)))
      (div_nonneg hβ.le (mul_nonneg (Nat.cast_nonneg N) p.2.1))).expectedMaximum)
      (𝓝[>] (0:unitInterval)) (𝓝 (P.expectedMaximum+β)) := by
  have hP : Tendsto (fun p : unitInterval => (p:ℝ)) (𝓝[>] (0:unitInterval)) (𝓝 (0:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hBound : ∀ᶠ p : unitInterval in 𝓝[>] (0:unitInterval),
      |(P.appendJackpots N p (β/((N:ℝ)*(p:ℝ)))
        (div_nonneg hβ.le (mul_nonneg (Nat.cast_nonneg N) p.2.1))).expectedMaximum-
        (P.expectedMaximum+β)|≤(H+β)*(N:ℝ)*(p:ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact rareJackpot_expectedMaximum_error P hN hH hβ hbound p hp
  have hLim : Tendsto (fun p : unitInterval => (H+β)*(N:ℝ)*(p:ℝ))
      (𝓝[>] (0:unitInterval)) (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hP.const_mul ((H+β)*(N:ℝ))
  have hAbs := squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hBound hLim
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using hAbs

end ProphetSecretary.Model.MultiJackpot
