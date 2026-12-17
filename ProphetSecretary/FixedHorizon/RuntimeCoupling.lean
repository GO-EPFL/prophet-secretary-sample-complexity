import ProphetSecretary.FixedHorizon.RuntimeFamily
import ProphetSecretary.FixedHorizon.HybridMix

/-! # Coupling all three possible offsets with the exact empirical rules -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}

lemma mixed_decide (Q : Instance n) (z d s width mix : ℝ) (r : (Unit × ℝ) × ℝ)
    (t : ℝ) (i : Fin n) (x : ℝ) (H : History n) :
    (mixedRule Q z d s width mix).decide r t i x H =
      (canonicalCappedPolicy Q (z + offset d s width mix r t H)).decide r.1.1 t i x H := by
  simp only [mixedRule,Policy.uniformMix,Policy.comapSeed,clippedRule,countRule,hybrid,
    forced,cappedHistoryThresholdPolicy,forcedThreshold,canonicalCappedPolicy,canonicalCappedThreshold,
    offset,ite_self]
  split_ifs <;> simp [sub_eq_add_neg]

def project (w : World n (RunSeed n J S)) : World n (PolicyQueryArray n J S) :=
  (w.1,w.2.1,w.2.2.1.1)

lemma project_preserving [MeasurableSpace S] (P : Instance n) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (project (n:=n) (J:=J) (S:=S)) (P.worldLaw (runLaw ν))
      (P.worldLaw (policyQueryArrayLaw ν)) := by
  have hs : MeasurePreserving (fun r : RunSeed n J S => r.1.1) (runLaw ν) (policyQueryArrayLaw ν) :=
    (measurePreserving_fst (μ:=policyQueryArrayLaw ν) (ν:=Instance.uniformClock)).comp
      (measurePreserving_fst (ν:=Instance.uniformClock))
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hs)

variable [MeasurableSpace S] [NeZero n] [NeZero m]

def bad (lo a : ℝ) (estimate : ContinuationEstimator n m S) (q : Reservoir n m) (j : Fin (J+1)) :
    Set (World n (PolicyQueryArray n J S)) :=
  {ω | (frozenDiscreteFamilyPolicy (lo+a) (1/4+a) estimate q j).actionDisagreement
    (canonicalCappedPolicy (totalEmpiricalInstance (calibratedReservoir q))
      (familyCoefficient lo (1/4) J j.val + a)) ω.2.2 ω.1 ω.2.1}

lemma offset_disagreement (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    {lo a : ℝ} (hlo : 0 < lo) (hord : lo ≤ 1/4) (ha : |a| ≤ lo/2)
    (estimate : ContinuationEstimator n m S)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × S))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (hq : ∀ i l,0≤q i l)
    (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m (lo/2) < |estimate (calibratedReservoir q) A u z s-
        (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤
        discretePolicyFailureBound n m J) (j : Fin (J+1)) :
    (P.worldLaw (runLaw ν)).real (project ⁻¹' bad lo a estimate q j) ≤ 3/(m:ℝ) := by
  let y := calibratedReservoir q
  let Q := totalEmpiricalInstance y
  let z := familyCoefficient (lo+a) (1/4+a) J j.val
  let νa := policyQueryArrayLaw (n:=n) (J:=J) ν
  have ho : lo+a ≤ 1/4+a := by linarith
  have hz (l : ℕ) : familyCoefficient (lo+a) (1/4+a) J l ∈ Icc (lo/2) 4 := by
    have h := familyCoefficient_range ho J l
    exact ⟨by linarith only [h.1,(abs_le.mp ha).1],by linarith only [h.2,(abs_le.mp ha).2,hord]⟩
  have hz0 := (half_pos hlo).trans_le (hz j.val).1
  have hbad : MeasurableSet (bad lo a estimate q j) := by
    unfold bad
    rw [←family_shift]
    exact Policy.measurableSet_actionDisagreement _ _
      (frozenDiscreteFamilyPolicy_isMeasurable _ _ _ he q j)
      (canonicalCappedPolicy_isMeasurable Q (totalEmpiricalInstance_integrable _) hz0.le)
  rw [Measure.real, (project_preserving P ν).measure_preimage hbad.nullMeasurableSet]
  let θ : PolicyQueryArray n J S → ℝ → Fin n → History n → ℝ :=
    fun r => familyThreshold (lo+a) (1/4+a) estimate j (y,r)
  have hh : 0 ≤ discretePolicyAccuracy m (lo/2) := by unfold discretePolicyAccuracy; positivity
  have hEvent := familyThresholdError_probability_le P ν ho estimate he y
    (calibratedReservoir_nonnegative q hq) hh
    (fun l => ⟨(half_pos hlo).le.trans (hz l).1,(hz l).2⟩) hConf j
  rw [discretePolicyFailureBound_mul_slots] at hEvent
  have hd := cappedThreshold_actionDisagreement_probability Q P (totalEmpiricalInstance_integrable y)
    νa θ hz0 hh
  have hBoundary := discretePolicyBoundaryLoss_le (m:=m) (half_pos hlo) (hz j.val).1
    (Q.tailCount_nonnegative 0) (calibratedReservoir_design_count q) hP
  have hm1 : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
  have hInv : 1/(m:ℝ)^2≤1/(m:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith only [hm1])
  unfold bad
  rw [←family_shift]
  exact hd.trans ((add_le_add (hEvent.trans hInv) hBoundary).trans_eq (by ring))

theorem family_disagreement (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    {lo d : ℝ} (hlo : 0 < lo) (hord : lo ≤ 1/4) (hd : 0 ≤ d) (hd' : d ≤ lo/2)
    (s width mix : ℝ) (estimate : ContinuationEstimator n m S)
    (he : Measurable (fun p : Reservoir n m × (Finset (Fin n) × (ℝ × (ℝ × S))) =>
      estimate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (q : Reservoir n m) (hq : ∀ i l,0≤q i l)
    (hP : P.positiveCount≤calibratedCountCutoff m)
    (hConf : ∀ (A : Finset (Fin n)) (u z : ℝ),u∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 4 →
      ν.real {s | discretePolicyAccuracy m (lo/2) < |estimate (calibratedReservoir q) A u z s-
        (totalEmpiricalInstance (calibratedReservoir q)).continuationValue A u 1 z|}≤
        discretePolicyFailureBound n m J) (j : Fin (J+1)) :
    (P.worldLaw (runLaw ν)).real {ω | ∃ i,
      (family lo d s width mix estimate j).action (q,ω.2.2) Finset.univ ω.1 ω.2.1 i ≠
      (mixedRule (totalEmpiricalInstance (calibratedReservoir q))
        (familyCoefficient lo (1/4) J j.val) d s width mix).action (coins ω.2.2)
          Finset.univ ω.1 ω.2.1 i} ≤ 9/(m:ℝ) := by
  let E := fun a => project ⁻¹' bad lo a estimate q j
  let μ := P.worldLaw (runLaw (n:=n) (J:=J) ν)
  have h (a : ℝ) (ha : |a| ≤ lo/2) : μ.real (E a) ≤ 3/(m:ℝ) :=
    offset_disagreement P ν hlo hord ha estimate he q hq hP hConf j
  have hU : μ.real (E 0 ∪ E d ∪ E (-d)) ≤ 9/(m:ℝ) := by
    refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add (h 0 (by rw [abs_zero]; positivity)) (h d (by rwa [abs_of_nonneg hd])))
      (h (-d) (by rwa [abs_neg, abs_of_nonneg hd]))).trans_eq (by ring)
  refine (measureReal_mono ?_).trans hU
  rintro ω ⟨i,hi⟩
  let H := history Finset.univ ω.1 ω.2.1 (ω.2.1 i)
  let a := offset d s width mix (coins ω.2.2) (ω.2.1 i) H
  have ha : ω ∈ E a := by
    refine ⟨i,?_⟩
    unfold Policy.action at hi
    rw [mixed_decide] at hi
    exact hi
  rcases (show a=0 ∨ a=d ∨ a= -d from offset_cases _ _ _ _ _ _ _) with h|h|h
  · exact Or.inl (Or.inl (h ▸ ha))
  · exact Or.inl (Or.inr (h ▸ ha))
  · exact Or.inr (h ▸ ha)

end

end ProphetSecretary.FixedHorizon.Runtime
