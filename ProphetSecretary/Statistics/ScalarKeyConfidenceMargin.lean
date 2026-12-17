import ProphetSecretary.Statistics.ScalarKeyFairQuery

/-! # The unused accuracy margin in the finite-bit scalar query -/

open MeasureTheory Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ} [∀ i, NeZero (k i)]

/-- The checked deterministic bias is `h/3` and the median deviation is
`h/2`, so the original query parameters give the sharper `5h/6` contract. -/
lemma scalarKeyRoundedQuery_margin (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (N : ℕ) (hN : 0<N)
    (x : ScalarPlannerState n) (r : ℕ) (h p : ℝ) (hh : 0<h) (hp : 0<p) (hp1 : p<1)
    (H : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (hPrec : (scalarPlannerWeight y x.1)^2*(1/3:ℝ)^r/16≤(h/2)^2/64)
    (hGrid : scalarPlannerWeight y x.1*(4+((n:ℝ)+1)^2)/h≤N) :
    (Measure.pi (fun _ : Fin (confidenceCopyCount p H) => sixSampleTreeLaw (independentKeySeedLaw n) r)).real
      {s | 5*h/6 < |(scalarKeyRoundedQuery y N hN x r p H s).value-scalarPlannerValue y hy x|}≤p := by
  let v := scalarPlannerValue y hy x
  let w := scalarPlannerWeight y x.1*scalarKeyRoundedValue y N hN x
  let μ := sixSampleTreeLaw (independentKeySeedLaw n) r
  by_cases hx : (scalarKeyRecursion y).isEmpty x=true
  · have he : (scalarKeyRecursion y).emptyValue x=v := by
      have ha : plannerActive y x.1=∅ := of_decide_eq_true hx
      simp [v,scalarPlannerValue,scalarKeyRecursion,scalarPlannerRecursion,ha,Model.Instance.continuationValue_empty]
    have hn : ¬5*h/6<(0:ℝ) := not_lt.mpr (by positivity)
    simpa only [scalarKeyRoundedQuery,hx,if_true,he,v,sub_self,abs_zero,hn,Set.setOf_false,measureReal_empty] using hp.le
  · have hv := scalarPlannerValue_bounds y hy hcap x
    have hBias : |w-v|≤h/3 := by
      rw [abs_sub_comm]
      exact scalarKeyRoundedValue_bias_tolerance y hy hcap N hN x hh hGrid
    have hc := confidenceMedianCopies_correct μ (scalarKeyRoundedSingle y N hN x r)
      (measurable_scalarKeyRoundedSingle_value y N hN x r) w (h/2) p (by positivity) hp hp1 H
      (integrable_scalarKeyRoundedSingle_sq_error y hcap N hN x r)
      ((scalarKeyRoundedSingle_sq_error y hcap N hN x r).trans hPrec)
      (13^r+1) (scalarKeyRoundedSingle_work y N hN x r)
    apply (measureReal_mono (μ := Measure.pi (fun _ : Fin (confidenceCopyCount p H) => μ)) ?_).trans hc.2.1
    intro s hs
    change h/2 < |(confidenceMedianCopies p H (scalarKeyRoundedSingle y N hN x r) s).value-w|
    by_contra! hn
    let a := (confidenceMedianCopies p H (scalarKeyRoundedSingle y N hN x r) s).value
    have hTri : |a-v|≤|a-w|+|w-v| := by
      calc
        _ = |(a-w)+(w-v)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hClip := (clipFive_abs_sub_le a hv.1 hv.2).trans hTri
    have hs' : 5*h/6 < |clipFive a-v| := by
      simpa only [Set.mem_setOf_eq,scalarKeyRoundedQuery,if_neg hx,a,v] using hs
    linarith only [hs',hClip,hBias,hn]

lemma scalarKeyFairQuery_margin (y : (i : Fin n) → Fin (k i) → ℝ)
    (hy : ∀ i j,0≤y i j) (hcap : ∀ i j,y i j≤1) (b : ℕ) (x : ScalarPlannerState n) (r : ℕ)
    (h p : ℝ) (hh : 0<h) (hp : 0<p) (hp1 : p<1) (H : ∃ j : ℕ,(1/4:ℝ)^j≤p)
    (hPrec : (scalarPlannerWeight y x.1)^2*(1/3:ℝ)^r/16≤(h/2)^2/64)
    (hGrid : scalarPlannerWeight y x.1*(4+((n:ℝ)+1)^2)/h≤((2^b:ℕ):ℝ)) :
    (Measure.pi (fun _ : Fin (confidenceCopyCount p H) => sixSampleTreeLaw (independentKeyFairSeedLaw n b) r)).real
      {s | 5*h/6 < |(scalarKeyFairQuery y b x r p H s).value-scalarPlannerValue y hy x|}≤p := by
  let m := confidenceCopyCount p H
  let v := scalarPlannerValue y hy x
  let μ := sixSampleTreeLaw (independentKeySeedLaw n) r
  let μb := sixSampleTreeLaw (independentKeyFairSeedLaw n b) r
  let ν := sixSampleTreeLaw (independentKeyRoundedSeedLaw n (2^b) (by positivity)) r
  let R := scalarKeyQueryAtLevel y x r p H
  let B := {s | 5*h/6 < |(R s).value-v|}
  have hi := scalarKeyQueryAtLevel_correct y hy hcap x r h p hh hp hp1 H
    (hPrec.trans (by nlinarith [sq_nonneg h]))
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hi.1.sub measurable_const))
  have hr := measurePreserving_sixSampleTreeMap (measurePreserving_independentKeyRoundSeed n (2^b) (by positivity)) r
  have hb := measurePreserving_sixSampleTreeMap (measurePreserving_independentKeyFairSeedReal n b) r
  have hrπ := measurePreserving_pi (fun _ : Fin m => μ) (fun _ : Fin m => ν) (fun _ => hr)
  have hbπ := measurePreserving_pi (fun _ : Fin m => μb) (fun _ : Fin m => ν) (fun _ => hb)
  have hRound := scalarKeyRoundedQuery_margin y hy hcap (2^b) (by positivity) x r h p hh hp hp1 H hPrec hGrid
  have hPre : {s | 5*h/6 < |(scalarKeyRoundedQuery y (2^b) (by positivity) x r p H s).value-v|}=
      (fun s j => sixSampleTreeMap (independentKeyRoundSeed (2^b) (by positivity)) r (s j)) ⁻¹' B := by
    ext s
    simp only [Set.mem_setOf_eq,Set.mem_preimage,B,R,scalarKeyRoundedQuery_eq_map]
  have hEq : (Measure.pi (fun _ : Fin m => μb)).real
      {s | 5*h/6 < |(scalarKeyFairQuery y b x r p H s).value-v|}=
      (Measure.pi (fun _ : Fin m => μ)).real
      {s | 5*h/6 < |(scalarKeyRoundedQuery y (2^b) (by positivity) x r p H s).value-v|} := by
    change (Measure.pi (fun _ : Fin m => μb)).real
      ((fun s j => sixSampleTreeMap (independentKeyFairSeedReal b) r (s j)) ⁻¹' B)=_
    rw [hPre,Measure.real,Measure.real,←Measure.map_apply hbπ.measurable hB,hbπ.map_eq,
      ←Measure.map_apply hrπ.measurable hB,hrπ.map_eq]
  exact hEq.le.trans hRound

end ProphetSecretary.Statistics
