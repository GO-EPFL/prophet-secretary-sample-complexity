import ProphetSecretary.FixedHorizon.UpperSelectedGain
import ProphetSecretary.FixedHorizon.UpperConstants

/-!
# A positive reach margin for a selected empirical coefficient

The constants are uniform in the horizon, the distribution, the sample
budget, the independent auxiliary data and the measurable selector.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

theorem hybrid_reach_nonnegative (P Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (i : Fin n)
    {z d s width : ℝ} (hd : 0 ≤ d) (hz : d ≤ z) (hw : 8 ≤ width) :
    let π := countRule Q z d s width
    π.meanDuration P coinLaw ≤ π.reachProbability P coinLaw i := by
  let hi := forced Q z (z+d) s
  let lo := forced Q z (z-d) s
  let π := countRule Q z d s width
  let ν := Measure.dirac ()
  have h1 := hd.trans hz
  have h2 : 0 ≤ z+d := add_nonneg h1 hd
  have h3 := sub_nonneg.mpr hz
  have hhi : hi.IsMeasurable := forced_measurable Q hQ h1 h2 s
  have hlo : lo.IsMeasurable := forced_measurable Q hQ h1 h3 s
  have hstart : agreeThrough s hi lo := forced_common Q z (z+d) (z-d) s
  have hπ := countRule_measurable Q hQ hd hz s width
  change π.meanDuration P (ν.prod Instance.uniformClock) ≤
    π.reachProbability P (ν.prod Instance.uniformClock) i
  rw [π.reachProbability_eq_mean_pending hπ]
  unfold Policy.meanDuration Policy.pendingTime π countRule
  rw [hybrid_mean_on P ν width hhi hlo hstart, hybrid_mean_on P ν width hhi hlo hstart]
  simp_rw [countForSet_pending, countForSet_univ]
  have hx : Measurable (fun ω : World n Unit => centeredCount s ω.2.1) :=
    (centeredCount_measurable s).comp (measurable_fst.comp measurable_snd)
  have he : Measurable (fun ω : World n Unit => early s (ω.2.1 i)) :=
    (early_measurable s).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  refine integral_mono
    (branch_integrable width hx (P.integrable_worldTime ν hi hhi Finset.univ)
      (P.integrable_worldTime ν lo hlo Finset.univ))
    (branch_integrable width (hx.add he) (P.integrable_pendingTime ν hi hhi i)
      (P.integrable_pendingTime ν lo hlo i)) ?_
  intro ω
  exact branch_reach_nonneg hw (early_mem _ _)
    (forced_order Q hQ z s h3 (show z-d ≤ z+d by linarith) ω)
    (forced_domination Q hQ h1 h2 s i ω) (forced_domination Q hQ h1 h3 s i ω)

lemma training_error_small {lo S κ s : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
    (hS : 0 ≤ S) (hκ : 0 < κ) (hs : 0 < s) :
    ∃ H : ℝ, 0 < H ∧ ∀ (n k : ℕ) (P : Instance n), P.totalFirstMoment ≤ S →
      ∀ d : ℝ, 0 < d → H ≤ (k:ℝ)*d^2 →
        s * ((2 + 1/s) * errorRate P (lo/2) k) ≤ s * κ * d / 8 := by
  let K := empiricalCandidateRegretConstant (lo/2) (1/2)
  have hK : 0 < K := empiricalCandidateRegretConstant_positive (half_pos hlo) (by linarith)
  let B := 8/(lo/2) * (K*S*(1+S))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let L := 2 + 1/s
  have hL : 0 < L := by dsimp [L]; positivity
  let H := (B+1) * (8*L)^2 / κ^2
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H,hH,?_⟩
  intro n k P hPS d hd hkd
  have hk : 0 < (k:ℝ) := pos_of_mul_pos_left (hH.trans_le hkd) (sq_nonneg d)
  have hP0 := P.totalFirstMoment_nonnegative
  have hsmall : errorRate P (lo/2) k ≤ κ*d/(8*L) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hbound : 8/(lo/2) * (K * P.totalFirstMoment * (1+P.totalFirstMoment)) ≤ B :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hPS hK.le) (by linarith)
          (by positivity) (by positivity)) (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ hk, div_pow]
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ (by positivity)]
    have hbig := (div_le_iff₀ (sq_pos_of_pos hκ)).mp hkd
    change 8/(lo/2) * (K * P.totalFirstMoment * (1+P.totalFirstMoment)) * (8*L)^2 ≤ _
    linarith only [hbig,mul_le_mul_of_nonneg_right hbound (sq_nonneg (8*L)),sq_nonneg (8*L)]
  have hleft := (le_div_iff₀ (by positivity : 0 < 8*L)).mp hsmall
  change s * (L * errorRate P (lo/2) k) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hleft hs.le]

theorem positive_selected_count_gain {lo S μ : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
    (hS : 0 ≤ S) (hμ : 0 < μ) :
    ∃ s κ d₀ M H c : ℝ, s ∈ Ioo (0:ℝ) (1/4) ∧ 0 < κ ∧ 0 < d₀ ∧ d₀ ≤ lo/8 ∧
      1 ≤ M ∧ 0 < H ∧ 0 < c ∧
      ∀ (n : ℕ) (P : Instance n), (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) →
      P.totalFirstMoment ≤ S → μ ≤ P.expectedMaximum → P.expectedMaximum ≤ 1/64 →
      ∀ (k : ℕ) [NeZero k] (Seed : Type) [MeasurableSpace Seed]
        (ν : Measure Seed) [IsProbabilityMeasure ν] (Z : Reservoir n k × Seed → ℝ),
      Measurable Z → (∀ p, Z p ∈ Icc lo (1/4:ℝ)) →
      ∀ d ∈ Ioc (0:ℝ) d₀, H ≤ (k:ℝ)*d^2 →
      1/2 ≤ ((P.reservoirLaw k).prod ν).real (acceptedGap P Z κ d) →
      ∀ i : Fin n,
      c * d / Real.sqrt (n:ℝ) ≤
        ∫ p, frozenGain P i Z d s (8*M*Real.sqrt (n:ℝ)) p ∂(P.reservoirLaw k).prod ν := by
  obtain ⟨s,κ,d₀,hs,hκ,hd₀,hdmax,hgain⟩ := selected_count_gain hlo hl hS hμ
  have hs0 := hs.1
  obtain ⟨H,hH,hm⟩ := training_error_small hlo hl hS hκ hs0
  let M := 1+16/(lo*s*κ)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM0 : 0 < M := by linarith
  refine ⟨s,κ,d₀,M,H,s*κ/(32*M),hs,hκ,hd₀,hdmax,hM,hH,by positivity,?_⟩
  intro n P hcap hPS hmin hmax k _ Seed _ ν _ Z hZ hRange d hd hkd hprob i
  have hd0 := hd.1
  have hx := hgain n P hcap hPS hmin hmax k Seed ν Z hZ hRange d hd M hM i
  have ht : (2*d/lo)/M^2 ≤ s*κ*d/8 := by
    rw [div_le_iff₀ (by positivity),div_le_iff₀ hlo]
    have hbig : 16/(lo*s*κ) ≤ M^2 := by
      have hlarge : 16/(lo*s*κ) ≤ M := le_add_of_nonneg_left zero_le_one
      exact hlarge.trans (by nlinarith only [hM])
    have hmul := (div_le_iff₀ (by positivity : 0 < lo*s*κ)).mp hbig
    linarith only [mul_le_mul_of_nonneg_left hmul hd0.le]
  have hn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))
  apply count_gain_scale hs0 hκ hd0 hprob hM0 hn (hm n k P hPS d hd0 hkd) ht
  dsimp only at hx
  linarith only [hx]

end

end ProphetSecretary.FixedHorizon
