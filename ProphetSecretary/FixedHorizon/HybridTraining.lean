import ProphetSecretary.FixedHorizon.HybridRaw
import ProphetSecretary.Model.PolicySeedScalarTransport

/-! # Measurability of the actual conditional regret and the clipping comparison -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable section

variable {n k : ℕ} [NeZero k] {Seed : Type} [MeasurableSpace Seed]

def frozenHybridRegret (P : Instance n) (Z : Reservoir n k × Seed → ℝ) (d s width : ℝ)
    (p : Reservoir n k × Seed) : ℝ :=
  policyRegret P coinLaw (countRule (totalEmpiricalInstance p.1) (Z p) d s width) (Z p)

def frozenClippedRegret (P : Instance n) (Z : Reservoir n k × Seed → ℝ)
    (p : Reservoir n k × Seed) : ℝ :=
  policyRegret P (Measure.dirac ()) (clippedRule (totalEmpiricalInstance p.1) (Z p)) (Z p)

def frozenMixedRegret (P : Instance n) (Z : Reservoir n k × Seed → ℝ) (d s width mix : ℝ)
    (p : Reservoir n k × Seed) : ℝ :=
  policyRegret P mixedLaw (mixedRule (totalEmpiricalInstance p.1) (Z p) d s width mix) (Z p)

lemma frozenHybridRegret_measurable (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) {d : ℝ} (hd : 0 ≤ d) (hzd : ∀ p, d ≤ Z p) (s width : ℝ) :
    Measurable (frozenHybridRegret P Z d s width) := by
  let H := selectedHybrid Z d s width
  let A := Reservoir n k × Seed
  let Ω := A × World n (Unit × ℝ)
  let seed := fun r : Ω => (r.1,r.2.2.2.2)
  let X := fun r : Ω => r.2.1
  let U := fun r : Ω => r.2.2.1
  have hM := selectedHybrid_measurable hZ hd hzd s width
  have hs : Measurable seed := by unfold seed; fun_prop
  have hx (j : Fin n) : Measurable (fun r : Ω => X r j) := by unfold X; fun_prop
  have hu (j : Fin n) : Measurable (fun r : Ω => U r j) := by unfold U; fun_prop
  have hT := H.measurable_stoppingTime hM hs hx hu Finset.univ
  have hR := H.measurable_reward hM hs hx hu Finset.univ
  have hpay := ((measurable_const (a := (1:ℝ))).mul hR).add ((hZ.comp measurable_fst).mul hT)
  have hm := (hpay.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw coinLaw)).measurable
  have hv := P.measurable_scalarValue_coefficients hP (W := fun _ => 1) measurable_const
    hZ (fun _ => zero_le_one) (fun p => hd.trans (hzd p))
  convert hv.sub hm using 1
  funext p
  refine congrArg (fun a => optimalScalarValue P 1 (Z p) - a) ?_
  apply integral_congr_ae
  filter_upwards with ω
  have he := H.outcomes_eq_of_actions_eq
    (countRule (totalEmpiricalInstance p.1) (Z p) d s width) (p,ω.2.2.2) ω.2.2
    Finset.univ ω.1 ω.2.1
    (fun i => selectedHybrid_decide Z d s width p ω.2.2.2 _ i _ _)
  exact congrArg₂ (· + ·) (congrArg ((1:ℝ)*·) he.1.symm) (congrArg (Z p * ·) he.2.symm)

lemma frozenHybridRegret_integrable (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) {d : ℝ} (hd : 0 ≤ d) (hzd : ∀ p, d ≤ Z p)
    (hZ' : ∀ p, Z p ≤ 1/4) (s width : ℝ)
    (D : Measure (Reservoir n k × Seed)) [IsProbabilityMeasure D] :
    Integrable (frozenHybridRegret P Z d s width) D := by
  apply Integrable.of_bound
    (frozenHybridRegret_measurable P hP hZ hd hzd s width).aestronglyMeasurable
      (P.expectedMaximum + 1/4)
  filter_upwards with p
  have h := policyRegret_bounds P hP coinLaw _
    (countRule_measurable _ (totalEmpiricalInstance_integrable p.1) hd (hzd p) s width)
    (hd.trans (hzd p))
  rw [Real.norm_eq_abs,frozenHybridRegret,abs_of_nonneg h.1]
  exact h.2.trans (add_le_add le_rfl (hZ' p))

lemma policyRegret_extra_coin (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (C : Policy Unit n) (hC : C.IsMeasurable)
    (z : ℝ) :
    policyRegret P coinLaw (C.comapSeed Prod.fst) z =
      policyRegret P (Measure.dirac ()) C z := by
  let π := RandomizedPolicy.ofRule (Measure.dirac ()) C hC
  have hp : MeasurePreserving (Prod.fst : Unit × ℝ → Unit) coinLaw (Measure.dirac ()) :=
    measurePreserving_fst
  exact congrArg (fun a => optimalScalarValue P 1 z - a)
    (π.pullbackSeed_scalarObjective coinLaw Prod.fst measurable_fst hp P hP 1 z)

omit [MeasurableSpace Seed] in
lemma frozenClippedRegret_eq (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {Z : Reservoir n k × Seed → ℝ}
    (hz : ∀ p, 0 ≤ Z p) :
    frozenClippedRegret P Z = frozenHybridRegret P Z 0 0 0 := by
  funext p
  let Q := totalEmpiricalInstance p.1
  have he : countRule Q (Z p) 0 0 0 =
      (clippedRule Q (Z p)).comapSeed (Prod.fst : Unit × ℝ → Unit) := by
    refine congrArg Policy.mk ?_
    funext r t j x H
    simp [clippedRule]
  change _ = policyRegret P coinLaw (countRule Q (Z p) 0 0 0) (Z p)
  rw [he]
  exact (policyRegret_extra_coin P hP (clippedRule Q (Z p)) (forced_measurable Q (totalEmpiricalInstance_integrable _)
    (hz p) (hz p) 0) (Z p)).symm

end

end ProphetSecretary.FixedHorizon
