import ProphetSecretary.FixedHorizon.ClockBenchmark
import ProphetSecretary.FixedHorizon.ClockTest
import ProphetSecretary.FixedHorizon.CompressionFinal
import ProphetSecretary.FixedHorizon.UniformClocks
import ProphetSecretary.FixedHorizon.HorizonOrder
import ProphetSecretary.Model.FiniteDurationResponse

/-! # The fixed-horizon lower bound, including adaptive sampling

At each sufficiently large horizon, a bounded product with half as
many coordinates supplies the two tilted distributions. The remaining
coordinates implement the duration test. We quantify over every learner
directly, including the case of zero target error.
-/

open MeasureTheory Filter Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Probability

private lemma half_size {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    x / ((n/2 : ℕ):ℝ) ≤ 3*x/(n:ℝ) := by
  have hm : 0 < n/2 := by omega
  have hi : (n:ℝ) ≤ 3*((n/2 : ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hi hx]

/-- Paper label `prop:fixed-horizon-lower`. The constants are uniform
in the horizon, accuracy, number of requests and learner. -/
theorem fixed_horizon_lower :
    ∃ a B ε₀ : ℝ, 0 < a ∧ 0 < B ∧ 0 < ε₀ ∧ ∀ᶠ n : ℕ in atTop,
      (0 ≤ horizonRatio n - optimalCompetitiveRatio ∧
        horizonRatio n - optimalCompetitiveRatio ≤ B/(n:ℝ)) ∧
      ∀ ε ∈ Icc (0:ℝ) ε₀, ∀ k : ℕ, feasible n ε k → a * rate n ε ≤ (k:ℝ) := by
  obtain ⟨S,G,hS,hG,hfamily⟩ := exists_fixed_horizon_compression
  obtain ⟨K,hK,hclock⟩ := uniform_clock_control hS
  obtain ⟨δ,I,b,hδ,hI,hb,hresponse⟩ := finite_duration_response_nonzero 1 (1/8) (1/8)
    zero_lt_one (by norm_num) (by norm_num)
  let A := 2*((3*Real.sqrt I)^2+(1/16)^2*(8/(1/8)))*I
  let B := ((1/16)*(Real.sqrt I*Real.sqrt (Real.sqrt (8/(1/8)))))^(4/3:ℝ)
  let C := 8*I+(1/16)*(2*I)+1/2+50*I
  let J := 3*(G+K+10)
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨a,r,ha,hr,hscale⟩ := jackpot_fixed_rate
    (show (0:ℝ) < 1/16*b by positivity)
    (show 0 ≤ A by unfold A; positivity) (show 0 ≤ B by unfold B; positivity)
    (show 0 ≤ C by unfold C; positivity) hJ
  refine ⟨a/2,8*J,r/2,by positivity,by positivity,by positivity,?_⟩
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 hfamily
  filter_upwards [eventually_ge_atTop (2*m₀+2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3*G/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/r))] with n hn hδn hrn
  let m := n/2
  let N := n-m
  have hn2 : 2 ≤ n := by omega
  have hmn : m ≤ N := by unfold N m; omega
  have hn' : m+N = n := by unfold N m; omega
  have hm : 0 < m := by unfold m; omega
  have hN := hm.trans_le hmn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨P,w,hcap,hM,hw,hgap,hs⟩ := hm₀ m (by unfold m; omega)
  have hD := hclock m N hN hmn P hcap hs w hw
  have hg := hgap.trans (half_size hn2 hG)
  have haux {x : ℝ} (hx : 0 ≤ x) : x/(N:ℝ) ≤ 3*x/(n:ℝ) :=
    (div_le_div_of_nonneg_left hx (by positivity) (Nat.cast_le.mpr hmn)).trans (half_size hn2 hx)
  have hsum : normalizedScalarGap P w + (K+10)/N ≤ J/(n:ℝ) := by
    have hi := add_le_add hg (haux (show 0 ≤ K+10 by positivity))
    exact hi.trans_eq (by unfold J; ring)
  constructor
  · refine ⟨sub_nonneg.mpr (global_le_horizon (by omega)), ?_⟩
    have hf := horizon_of_clockControl P hN hcap hw hK hD
    rw [hn'] at hf
    have hk := div_le_div_of_nonneg_right (show K ≤ K+10 by linarith) (Nat.cast_nonneg N)
    linarith only [hf,hk,hsum,show 8*J/(n:ℝ) = 8*(J/n) by ring]
  have hsmall : normalizedScalarGap P w ≤ δ := by
    apply hg.trans
    rw [div_le_iff₀ hn0]
    linarith only [(div_le_iff₀ hδ).mp hδn]
  have hw1 : w ∈ Icc (1/8:ℝ) (1-1/8) := ⟨hw.1,by linarith only [hw.2]⟩
  obtain ⟨g,hg',hgb,hgm,hgi,hscore⟩ := hresponse m P hcap w hw1 hM hsmall
  intro ε hε k hfeas
  have hfeas' : feasible (m+N) ε k := hn'.symm ▸ hfeas
  obtain ⟨L,hL⟩ := hfeas'
  have hsize : ε+1/(n:ℝ) ≤ r := by
    have h1 : 1/(n:ℝ) ≤ r/2 := (div_le_iff₀ hn0).mpr (by linarith only [(div_le_iff₀ hr).mp hrn])
    linarith only [h1,hε.2]
  have hmain : a/(ε + 1/(n:ℝ)) ≤ (k:ℝ) := by
    apply hscale n k ε (by omega) hε.1 hsize
    intro t ht ht'
    have hh := finite_clock_test L P hN hcap hL hε.1 hw hK hD g hg' hgb hgm hgi _
      (P.valuePolicy_optimal (P.integrable_maximum_of_bounded hcap)
        (by linarith only [hw.1] : 0 < w) (by linarith only [hw.2] : 0 ≤ 1-w))
      hscore ht ht'
    have hj : 2*ε ≤ J*ε :=
      mul_le_mul_of_nonneg_right (by unfold J; linarith only [hG,hK]) hε.1
    have hj' : J*(ε+1/(n:ℝ)) = J*ε+J/n := by ring
    dsimp only at hh
    unfold A B C
    linarith only [hh,hsum,hj,hj']
  by_cases he : ε = 0
  · subst ε
    rw [rate_zero]
    exact (mul_le_mul_of_nonneg_right (by linarith : a/2 ≤ a) (Nat.cast_nonneg n)).trans
      (jackpot_zero_rate hmain)
  · rw [rate, if_neg he]
    exact jackpot_min_rate ha.le (lt_of_le_of_ne hε.1 (Ne.symm he)) hn0 hmain

end ProphetSecretary.FixedHorizon
