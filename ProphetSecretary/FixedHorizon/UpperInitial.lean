import ProphetSecretary.FixedHorizon.UpperShift
import ProphetSecretary.Model.RelativeValueBands
import ProphetSecretary.Model.HalfGuarantee

/-!
# The eligibility threshold is reached uniformly after reducing the coefficient

A decrease in the duration coefficient lowers every initial continuation.
A downward display shift cannot raise it. Thus every eligible observation
is accepted at the reduced coefficient, including at the initial time.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def initial (P : Instance n) (z : ℝ) (i : Fin n) : ℝ :=
  optimalScalarValue (P.restrictTo (Finset.univ.erase i)) 1 z

def upperCut (P : Instance n) (z h : ℝ) (i : Fin n) : ℝ := initial P z i - h

lemma initial_floor (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z : ℝ} (hz : 0 ≤ z) (i : Fin n) : z ≤ initial P z i :=
  durationWeight_le_optimalScalarValue _ (P.restrictTo_integrable_maximum _ hP) zero_le_one hz

lemma upperCut_ge (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z h : ℝ} (hz : 0 ≤ z) (hh : h ≤ z/2) (i : Fin n) : h ≤ upperCut P z h i := by
  unfold upperCut
  linarith only [initial_floor P hP hz i, hh]

theorem initial_mass_le (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {a : ℝ} (ha : 0 < a) (hb : ∀ i, a ≤ b i) :
    totalMass P b ≤ P.totalFirstMoment / a := by
  rw [le_div_iff₀ ha, totalMass, Finset.sum_mul, Instance.totalFirstMoment]
  apply Finset.sum_le_sum
  intro i _
  have hsub : Ioi (b i) ⊆ {x : ℝ | a ≤ x} := fun _ hx => (hb i).trans (le_of_lt hx)
  have h := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[P.law i] (fun x : ℝ => x) from P.nonnegative i)
    (P.integrable_maximum_iff.mp hP i) a
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) ha.le).trans h

theorem initial_drop (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z δ h : ℝ} (hδ : 0 < δ) (hsmall : δ < z)
    (hdrop : 2*h*(2*P.totalFirstMoment + (z-δ)) ≤ δ*(z-δ)) (i : Fin n) :
    initial P (z-δ) i + 2*h ≤ initial P z i := by
  let A := Finset.univ.erase i
  let Q := P.restrictTo A
  have hQ := P.restrictTo_integrable_maximum A hP
  have hw := sub_pos.mpr hsmall
  let π := Q.valuePolicy hQ zero_le_one hw.le
  have hwait := durationWeight_le_optimalScalarValue Q hQ zero_le_one hw.le
  have hbound := Q.valuePolicy_value_le_duration hQ zero_lt_one hw.le
  have hT := π.expectedDuration_nonnegative Q
  have hQm : Q.totalFirstMoment ≤ P.totalFirstMoment := P.totalFirstMoment_restrictTo_le _
  have htop := mul_le_mul_of_nonneg_left
    (show 2 * 1 * Q.totalFirstMoment + (z-δ) ≤ 2*P.totalFirstMoment + (z-δ) by linarith) hT
  have hden : 0 < 2*P.totalFirstMoment + (z-δ) := by linarith [P.totalFirstMoment_nonnegative]
  have hsmall' : 2*h ≤ δ * π.expectedDuration Q := by
    apply le_of_mul_le_mul_right _ hden
    have hD : z - δ ≤ π.expectedDuration Q * (2*P.totalFirstMoment + (z-δ)) :=
      hwait.trans (hbound.trans htop)
    linarith only [hdrop, mul_le_mul_of_nonneg_left hD hδ.le]
  have hopt : π.scalarObjective Q 1 (z-δ) = optimalScalarValue Q 1 (z-δ) :=
    Q.valuePolicy_optimal hQ zero_lt_one hw.le
  have hle := scalarObjective_le_optimal π Q hQ zero_le_one (hw.le.trans (by linarith : z-δ ≤ z))
  rw [π.scalarObjective_eq Q hQ] at hopt hle
  change optimalScalarValue Q 1 (z-δ) + 2*h ≤ optimalScalarValue Q 1 z
  linarith only [hopt, hle, hsmall']

lemma shifted_initial_le (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {b : Fin n → ℝ} {h z : ℝ} (hh : 0 ≤ h) (hb : ∀ i, h ≤ b i) (hz : 0 ≤ z)
    (i : Fin n) : initial (shiftedRows P b h hb) z i ≤ initial P z i := by
  let Q := shiftedRows P b h hb
  have hQ := shift_integrable P hP hh hb
  let A := Finset.univ.erase i
  exact (Q.restrictTo A).optimalScalarValue_mono_stopLoss (P.restrictTo A)
    (Q.restrictTo_integrable_maximum _ hQ) (P.restrictTo_integrable_maximum _ hP)
    (Q.stopLossLE_restrictTo P (shift_order P hP hh hb) A) zero_lt_one hz

lemma accepts_initial (P Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {b : Fin n → ℝ} {h z : ℝ} (hz : 0 ≤ z)
    (hinit : ∀ i, initial Q z i + h ≤ b i) :
    acceptsAbove ((Q.valuePolicy hQ zero_le_one hz).pullbackValuesIndexed
      (display b h) (display_measurable b h)) P b := by
  intro i
  filter_upwards [P.world_clocks_mem_unitInterval (Measure.dirac ())] with ω hω
  intro hval _
  let x := fun j => display b h j (ω.1 j)
  let t := ω.2.1 i
  let A := unseen (history Finset.univ x ω.2.1 t)
  have hAi : i ∈ A := by simp [A,t,unseen,history]
  have hmono := Q.valueThreshold_monotone hQ zero_lt_one hz () t i A Finset.univ
    hAi (Finset.subset_univ _)
  have htime := Q.valueThreshold_antitone_elapsedTime hQ zero_lt_one hz Finset.univ i (hω i).1
  have heq : Q.valueThreshold 1 z Finset.univ 0 i = initial Q z i := by
    simp [Instance.valueThreshold, Instance.continuationValue, initial]
  have hfinal : Q.valueThreshold 1 z A t i ≤ initial Q z i := hmono.trans (htime.trans_eq heq)
  change ((Q.valuePolicy hQ zero_le_one hz).rule.pullbackValuesBy id
    (fun _ => display b h)).action ω.2.2 Finset.univ ω.1 ω.2.1 i = true
  rw [Policy.pullbackValuesBy_action]
  change decide (Q.valueThreshold 1 z A t i ≤ display b h i (ω.1 i)) = true
  apply decide_eq_true
  rw [display, eligible, if_pos hval, mul_one]
  linarith only [hinit i, hval, hfinal]

lemma shifted_domination (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (b : Fin n → ℝ) (h : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    dominatesPending ((Q.valuePolicy hQ zero_le_one hz).pullbackValuesIndexed
      (display b h) (display_measurable b h)) := by
  intro i r x u _ _
  let π := Q.valuePolicy hQ zero_le_one hz
  let σ := π.rule.pullbackValuesBy id (fun _ => display b h)
  change σ.stoppingTime r Finset.univ x u ≤ σ.stoppingTime r (Finset.univ.erase i) x u
  simp only [σ, Policy.pullbackValuesBy_stoppingTime]
  exact thresholdPolicy.stoppingTime_le_pendingTime _
    (Q.valueThreshold_monotone hQ zero_lt_one hz) _ _ _ _

end

end ProphetSecretary.FixedHorizon
