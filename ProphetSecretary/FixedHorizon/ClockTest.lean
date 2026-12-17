import ProphetSecretary.FixedHorizon.ClockCost
import ProphetSecretary.LowerBound.DurationBayesUpper

/-! # Finite two-distribution testing with observable extra clocks

For each sign we evaluate the same learner. Averaging the two transfer
inequalities leaves exactly the quarter-regret term in the binary test.
-/
open MeasureTheory Set Filter
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Probability ProphetSecretary.LowerBound

variable {n N k : ℕ}

theorem finite_clock_test (L : Learner (n+N) k) (P : Instance n) (hN : 0 < N)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {ε w K I b t : ℝ} (hL : L.Guarantees (optimalCompetitiveRatio-ε)) (hε : 0 ≤ ε)
    (hw : w ∈ Icc (1/8:ℝ) (7/8)) (hK : 0 ≤ K) (hD : ClockControl P N w K)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i x, |g i x| ≤ 1) (hm : ∀ i, ∫ x, g i x ∂P.law i = 0)
    (hI : information P.law g ≤ I) (π : RandomizedPolicy n)
    (hopt : π.scalarObjective P w (1-w) = optimalScalarValue P w (1-w))
    (hr : b ≤ π.expectedDurationScore P g) (ht : 0 < t) (ht' : t ≤ 1/4) :
    let A := 2*((3*Real.sqrt I)^2+(1/16)^2*(8/(1/8)))*I
    let B := ((1/16)*(Real.sqrt I*Real.sqrt (Real.sqrt (8/(1/8)))))^(4/3:ℝ)
    let C := 8*I+(1/16)*(2*I)+1/2+50*I
    (1/16)*b*t ≤ normalizedScalarGap P w + 2*ε + (K+10)/N +
      A*(k:ℝ)*t^2 + B*t^(4/3:ℝ) + C*t^2 := by
  let sizes : ℕ → ℕ := fun _ => n
  let Q : ∀ j, Instance (sizes j) := fun _ => P
  let f : ∀ j, Fin (sizes j) → ℝ → ℝ := fun _ => g
  let W : ℕ → ℝ := fun _ => w
  have hba : ∀ i, ∀ᵐ x ∂P.law i, |g i x| ≤ 1 := fun i => Eventually.of_forall (hb i)
  let E := likelihoodExperiment sizes Q f (fun _ => hg) (fun _ => hba) (fun _ => hm) W
  let T := L.removeZeros
  have hi := (information_nonnegative P.law g).trans hI
  have hw1 : w ∈ Icc (1/8:ℝ) (1-1/8) := ⟨hw.1, by linarith only [hw.2]⟩
  have hw0 : w ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have hd : b ≤ deriv (E.durationExcess 0 π) 0 := by
    rw [likelihoodExperiment_durationExcess_deriv sizes Q zero_le_one (fun _ => hcap)
      f (fun _ => hg) (fun _ => hba) (fun _ => hm) W 0 π]
    exact hr
  have htest := likelihoodExperiment_duration_binary_with_regret sizes Q zero_le_one hi
    (show (0:ℝ) < 1/8 by norm_num) (fun _ => hcap) f (fun _ => hg) (fun _ => hb)
    (fun _ => hm) W (fun _ => hw1) (fun _ => hI) 0 T π hopt
    (show (0:ℝ) ≤ 1/16 by norm_num) ht.le ht' hd
  have hzero : E.law 0 0 = P :=
    likelihoodExperiment_law_zero sizes Q f (fun _ => hg) (fun _ => hba) (fun _ => hm) W 0
  have hgap : E.baseWeightGap 0 π 0 = normalizedScalarGap P w := by
    unfold Experiment.baseWeightGap Experiment.targetGap
    rw [hzero]
    change π.scalarObjective P w (1-w) - optimalCompetitiveRatio*(w*P.expectedMaximum+1-w) = _
    rw [hopt]
    unfold normalizedScalarGap scalarGap
    ring
  let R (s : ℝ) : Instance n := P.likelihoodWidePath g hg hba hm s
  let μ (s : ℝ) : Measure (Reservoir n k × T.Seed) := ((R s).reservoirLaw k).prod T.seedLaw
  let r := fun d : Reservoir n k × T.Seed => E.scalarRegret 0 (T.frozenRandomizedPolicy d.1 d.2)
  have heq (d : Reservoir n k × T.Seed) : r d = optimalScalarValue P w (1-w) -
      (T.frozenRandomizedPolicy d.1 d.2).scalarObjective P w (1-w) := by
    unfold r Experiment.scalarRegret
    rw [hzero]
    rfl
  have hri (s : ℝ) : Integrable r (μ s) := by
    letI : IsProbabilityMeasure T.seedLaw := T.probability
    letI : IsProbabilityMeasure ((R s).reservoirLaw k) := Instance.reservoirLaw_probability _ _
    have hP := P.integrable_maximum_of_bounded hcap
    unfold μ
    simp_rw [funext heq]
    exact (integrable_const _).sub (T.integrable_frozenScalarObjective P hP _ w (1-w))
  have hside (s u : ℝ) (hs : |s| ≤ 1/4) (hu : 1-w-u ∈ Icc (0:ℝ) 1) :
      -2*ε - (K+10)/N - 50*I*s^2 ≤
        E.trainedDurationShiftedExcess 0 T s u + (∫ d, r d ∂μ s)/4 := by
    have h := clock_control_transfer L P hN hcap hL hε hw0 hu hK hD g hg hba hm hI hs
    rw [funext heq]
    unfold Experiment.trainedDurationShiftedExcess Experiment.durationShiftedExcess
    rw [show E.weight 0 * (E.law 0 s).expectedMaximum + 1 - E.weight 0 - u =
      E.weight 0 * (E.law 0 s).expectedMaximum + (1-E.weight 0-u) by ring]
    exact h
  have hp := hside t (1/16) (by rwa [abs_of_pos ht]) ⟨by linarith [hw.2],by linarith [hw.1]⟩
  have hn := hside (-t) (-(1/16)) (by rwa [abs_neg,abs_of_pos ht])
    ⟨by linarith [hw.2],by linarith [hw.1]⟩
  change (E.trainedDurationShiftedExcess 0 T t (1/16)+
    E.trainedDurationShiftedExcess 0 T (-t) (-(1/16)))/2 +
    (∫ d : Reservoir n k × T.Seed, r d ∂binaryMixture (μ t) (μ (-t)))/4 ≤
    E.baseWeightGap 0 π 0-(1/16)*b*t+
      ((1/16)*(Real.sqrt I*Real.sqrt (Real.sqrt (8/(1/8)))))^(4/3:ℝ)*t^(4/3:ℝ)+
      (4*(1+1)*I+(1/16)*(2*I)+1/2+2*(((2*1+1)*Real.sqrt I)^2+
        (1/16)^2*(8/(1/8)))*(k:ℝ)*I)*t^2 at htest
  rw [hgap,integral_binaryMixture (hri t) (hri (-t))] at htest
  dsimp only
  linarith only [hp,hn,htest]

end ProphetSecretary.FixedHorizon
