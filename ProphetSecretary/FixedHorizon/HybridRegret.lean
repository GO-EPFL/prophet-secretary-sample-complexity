import ProphetSecretary.FixedHorizon.HybridTraining

/-! # Regret after validation chooses a coefficient

Each of the three coefficients may depend on every training and validation
observation. The mixing coin is independent of those data and is sampled
anew on the online trajectory. Only the count branch pays the displacement
cost. Its coefficient grows at most quadratically in the sum of means.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable section

variable {n k : ℕ} [NeZero k] {Seed : Type} [MeasurableSpace Seed]

theorem selected_hybrid_regret (P : Instance n) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hM : P.expectedMaximum ≤ 1/64) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    {lo d : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hRange : ∀ p, Z p ∈ Icc lo (1/4:ℝ))
    (hd : 0 ≤ d) (hd' : d ≤ lo/8) (s width : ℝ) :
    let D := (P.reservoirLaw k).prod ν
    Integrable (frozenHybridRegret P Z d s width) D ∧
      (∫ p, frozenHybridRegret P Z d s width p ∂D) ≤
        6*empiricalCandidateRegretConstant (lo/2) (1/2)*P.totalFirstMoment*(1+P.totalFirstMoment)/(k:ℝ) +
        128/lo^3 * P.totalFirstMoment * (1+P.totalFirstMoment)*d^2 := by
  let D := (P.reservoirLaw k).prod ν
  let C := 128/lo^3 * P.totalFirstMoment * (1+P.totalFirstMoment)*d^2
  let Zp := fun p => Z p + d
  let Zm := fun p => Z p - d
  have hP := P.integrable_maximum_of_bounded hcap
  have hI := frozenHybridRegret_integrable P hP hZ hd (fun p => by linarith [(hRange p).1])
    (fun p => (hRange p).2) s width D
  have hlh : lo/2 ≤ 1/2 := by linarith
  have hA := selected_raw_cost P hcap ν hZ (half_pos hlo) hlh
    (fun p => ⟨by linarith [(hRange p).1],by linarith [(hRange p).2]⟩)
  have hB := selected_raw_cost P hcap ν (Z:=Zp) (hZ.add measurable_const) (half_pos hlo) hlh
    (fun p => by unfold Zp; constructor <;> linarith [(hRange p).1,(hRange p).2])
  have hE := selected_raw_cost P hcap ν (Z:=Zm) (hZ.sub measurable_const) (half_pos hlo) hlh
    (fun p => by unfold Zm; constructor <;> linarith [(hRange p).1,(hRange p).2])
  have ht := integral_mono hI
    ((((hA.1.add hB.1).add hE.1).const_mul 2).add (integrable_const C))
    (fun p => count_cost P _ hP (totalEmpiricalInstance_integrable p.1) hM
      hlo (hRange p).1 (hRange p).2 hd hd' s width)
  rw [integral_add' (((hA.1.add hB.1).add hE.1).const_mul 2) (integrable_const C),
    integral_const_mul,integral_add' (hA.1.add hB.1) hE.1,integral_add' hA.1 hB.1,
    integral_const,probReal_univ,one_smul] at ht
  refine ⟨hI,ht.trans ?_⟩
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA.2 hB.2) hE.2)
    (by norm_num : (0:ℝ) ≤ 2)) (le_refl C)).trans_eq
  unfold C
  ring

theorem selected_clipped_regret (P : Instance n) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hM : P.expectedMaximum ≤ 1/64) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    {lo : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hRange : ∀ p, Z p ∈ Icc lo (1/4:ℝ)) :
    let D := (P.reservoirLaw k).prod ν
    Integrable (frozenClippedRegret P Z) D ∧
      (∫ p, frozenClippedRegret P Z p ∂D) ≤
        6*empiricalCandidateRegretConstant (lo/2) (1/2)*P.totalFirstMoment*(1+P.totalFirstMoment)/(k:ℝ) := by
  rw [frozenClippedRegret_eq P (P.integrable_maximum_of_bounded hcap)
    (fun p => hlo.le.trans (hRange p).1)]
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero,add_zero] using
    (selected_hybrid_regret P hcap hM ν hZ hlo hl hRange (le_refl 0) (by positivity) 0 0)

omit [MeasurableSpace Seed] in
lemma frozenMixedRegret_eq (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {Z : Reservoir n k × Seed → ℝ} {d mix : ℝ} (hd : 0 ≤ d)
    (hzd : ∀ p, d ≤ Z p) (hp : mix ∈ Icc (0:ℝ) 1) (s width : ℝ) (p : Reservoir n k × Seed) :
    frozenMixedRegret P Z d s width mix p =
      (1-mix)*frozenClippedRegret P Z p + mix*frozenHybridRegret P Z d s width p := by
  let Q := totalEmpiricalInstance p.1
  let z := Z p
  let H := countRule Q z d s width
  let C := clippedRule Q z
  let C' : Policy (Unit × ℝ) n := C.comapSeed Prod.fst
  let R := C'.uniformMix H mix
  have hQ := totalEmpiricalInstance_integrable p.1
  have hH := countRule_measurable Q hQ hd (hzd p) s width
  have hC : C.IsMeasurable := forced_measurable Q hQ (hd.trans (hzd p)) (hd.trans (hzd p)) 0
  have hC' : C'.IsMeasurable := Policy.comapSeed_isMeasurable measurable_fst C hC
  have hR : R.IsMeasurable := C'.uniformMix_isMeasurable H hC' hH mix
  have h1 := C'.uniformMix_expectedReward H hC' hH P hP coinLaw hp
  have h2 := C'.uniformMix_meanDuration H hC' hH P coinLaw hp
  let RR := RandomizedPolicy.ofRule mixedLaw R hR
  let CC := RandomizedPolicy.ofRule coinLaw C' hC'
  let HH := RandomizedPolicy.ofRule coinLaw H hH
  change RR.expectedReward P = (1-mix)*CC.expectedReward P + mix*HH.expectedReward P at h1
  change RR.expectedDuration P = (1-mix)*CC.expectedDuration P + mix*HH.expectedDuration P at h2
  change optimalScalarValue P 1 z - RR.scalarObjective P 1 z =
    (1-mix)*policyRegret P (Measure.dirac ()) C z + mix*(optimalScalarValue P 1 z-HH.scalarObjective P 1 z)
  rw [← policyRegret_extra_coin P hP C hC]
  change optimalScalarValue P 1 z - RR.scalarObjective P 1 z =
    (1-mix)*(optimalScalarValue P 1 z-CC.scalarObjective P 1 z) + _
  rw [RR.scalarObjective_eq P hP,CC.scalarObjective_eq P hP,HH.scalarObjective_eq P hP,h1,h2]
  ring

theorem selected_mixed_regret (P : Instance n) (hcap : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hM : P.expectedMaximum ≤ 1/64) (ν : Measure Seed) [IsProbabilityMeasure ν]
    {Z : Reservoir n k × Seed → ℝ} (hZ : Measurable Z)
    {lo d mix : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) (hRange : ∀ p, Z p ∈ Icc lo (1/4:ℝ))
    (hd : 0 ≤ d) (hd' : d ≤ lo/8) (hp : mix ∈ Icc (0:ℝ) 1) (s width : ℝ) :
    let D := (P.reservoirLaw k).prod ν
    Integrable (frozenMixedRegret P Z d s width mix) D ∧
      (∫ p, frozenMixedRegret P Z d s width mix p ∂D) ≤
        6*empiricalCandidateRegretConstant (lo/2) (1/2)*P.totalFirstMoment*(1+P.totalFirstMoment)/(k:ℝ) +
        mix*(128/lo^3 * P.totalFirstMoment * (1+P.totalFirstMoment)*d^2) := by
  have hP := P.integrable_maximum_of_bounded hcap
  have heq := frozenMixedRegret_eq P hP (Z := Z) hd
    (fun p => by linarith [(hRange p).1]) hp s width
  have hC := selected_clipped_regret P hcap hM ν hZ hlo hl hRange
  have hH := selected_hybrid_regret P hcap hM ν hZ hlo hl hRange hd hd' s width
  rw [funext heq]
  refine ⟨(hC.1.const_mul (1-mix)).add (hH.1.const_mul mix), ?_⟩
  rw [integral_add (hC.1.const_mul (1-mix)) (hH.1.const_mul mix),
    integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hC.2 (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hH.2 hp.1)).trans_eq (by ring)

end

end ProphetSecretary.FixedHorizon
