import ProphetSecretary.Analysis.SixSampleAccuracy
import ProphetSecretary.Analysis.SixSampleExecution
import ProphetSecretary.Statistics.SixSamplePrecision
import ProphetSecretary.Probability.MedianConfidence

/-! # A counted confidence-amplified six-sample query -/

open MeasureTheory Set

namespace ProphetSecretary.Analysis
open ProphetSecretary.Probability ProphetSecretary.Statistics

variable {State Seed Transition : Type*}

noncomputable def countedSixSampleQuery (D : MultilevelRecursion State Seed Transition ℝ)
    (frameWork : State → ℕ) (sampleWork : State → Seed → ℕ) (payoffWork : State → Transition → ℝ → ℕ)
    (x : State) (β h p : ℝ) (HL : ∃ r : ℕ, (1/3:ℝ)^r≤sixSamplePrecisionRatio β h)
    (HC : ∃ c : ℕ, (1/4:ℝ)^c≤p)
    (t : Fin (confidenceCopyCount p HC) → SixSampleTree Seed (countedSixSampleLevel β h HL).1) : MedianCopiesResult ℝ :=
  let r := countedSixSampleLevel β h HL
  let call := fun seed =>
    let q := countedSixSampleEstimate D frameWork sampleWork payoffWork r.1 x seed
    (β*q.1,q.2+3)
  let q := confidenceMedianCopies p HC call t
  {q with value := clipFive q.value,work := q.work+r.2+6}

theorem countedSixSampleQuery_correct [MeasurableSpace State] [MeasurableSpace Seed] [MeasurableSpace Transition]
    (D : MultilevelRecursion State Seed Transition ℝ) (hD : D.IsMeasurable)
    (hEmpty : ∀ x, D.isEmpty x=true → |D.emptyValue x|≤4) (hOffset : ∀ x, |D.offset x|≤4)
    (hPay : ∀ x y w, 0≤D.payoff x y w ∧ D.payoff x y w≤1)
    (hLip : ∀ x y, LipschitzWith 1 (D.payoff x y))
    (v : State → ℝ) (hv : Measurable v) (hvb : ∀ x, |v x|≤5)
    (hExact : ∀ x, D.isEmpty x=true → D.emptyValue x=v x)
    (μ : Measure Seed) [IsProbabilityMeasure μ]
    (hfix : ∀ x, D.isEmpty x=false → v x=D.offset x+
      (1/4)*∫ s, D.payoff x (D.sample x s) (v (D.child x (D.sample x s))) ∂μ)
    (frameWork : State → ℕ) (sampleWork : State → Seed → ℕ) (payoffWork : State → Transition → ℝ → ℕ)
    (W : ℕ) (hf : ∀ x, frameWork x≤W) (hs : ∀ x s, sampleWork x s≤W) (hpw : ∀ x y a, payoffWork x y a≤W)
    (x : State) (β h p : ℝ) (hβ : 1≤β) (hh : h∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) (1/2))
    (hRef : β*v x∈Icc (0:ℝ) 5)
    (HL : ∃ r : ℕ, (1/3:ℝ)^r≤sixSamplePrecisionRatio β h)
    (HC : ∃ c : ℕ, (1/4:ℝ)^c≤p) :
    let r := (countedSixSampleLevel β h HL).1
    let C := confidenceCopyCount p HC
    let Q := countedSixSampleQuery D frameWork sampleWork payoffWork x β h p HL HC
    Measurable (fun t => (Q t).value) ∧
      (Measure.pi fun _ : Fin C => sixSampleTreeLaw μ r).real {t | h < |(Q t).value-β*v x|}≤p ∧
      ∀ t, (Q t).work≤C*(100*(W+1)*13^r+3)+10*(C+1)^2+3*r+15 := by
  dsimp only
  let r := (countedSixSampleLevel β h HL).1
  let C := confidenceCopyCount p HC
  let call := fun seed : SixSampleTree Seed r =>
    let q := countedSixSampleEstimate D frameWork sampleWork payoffWork r x seed
    (β*q.1,q.2+3)
  have hcall : Measurable (fun t => (call t).1) := by
    change Measurable (fun t => β*(countedSixSampleEstimate D frameWork sampleWork payoffWork r x t).1)
    simp_rw [countedSixSampleEstimate_value]
    exact ((measurable_sixSampleEstimate D hD r).comp (measurable_const.prodMk measurable_id)).const_mul β
  have hMem : MemLp (fun t : SixSampleTree Seed r => (call t).1) 2 (sixSampleTreeLaw μ r) := by
    change MemLp (fun t => β*(countedSixSampleEstimate D frameWork sampleWork payoffWork r x t).1) 2 _
    simp_rw [countedSixSampleEstimate_value]
    exact (memLp_sixSampleEstimate D hD hEmpty hOffset hPay μ r x).const_mul β
  have hMSE : (∫ t, ((call t).1-β*v x)^2 ∂sixSampleTreeLaw μ r)≤h^2/64 := by
    have hE := integral_sixSampleEstimate_sq_error_le D hD hEmpty hOffset hPay hLip v hv hvb hExact μ hfix r x
    have hFactor : (fun t : SixSampleTree Seed r => ((call t).1-β*v x)^2)=
      fun t => β^2*(sixSampleEstimate D r x t-v x)^2 := by
      funext t
      dsimp only [call]
      rw [countedSixSampleEstimate_value]
      ring
    rw [hFactor,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hE (sq_nonneg β)).trans
      (by simpa only [r,mul_div_assoc] using countedSixSampleLevel_error hβ hh HL)
  have hWork (t : SixSampleTree Seed r) : (call t).2≤100*(W+1)*13^r+3 := by
    have h := countedSixSampleEstimate_work D frameWork sampleWork payoffWork W hf hs hpw r x t
    have hT := Nat.mul_le_mul_left (100*(W+1)) (sixSampleTreeWork_le r t)
    change (countedSixSampleEstimate D frameWork sampleWork payoffWork r x t).2+3≤_
    omega
  have hMedian := confidenceMedianCopies_correct (sixSampleTreeLaw μ r) call hcall (β*v x) h p hh.1 hp.1
    (hp.2.trans (by norm_num)) HC (hMem.sub (memLp_const (β*v x))).integrable_sq hMSE
    (100*(W+1)*13^r+3) hWork
  let M := confidenceMedianCopies p HC call
  have hClip : Measurable (fun t => clipFive (M t).value) := measurable_const.max (measurable_const.min hMedian.1)
  refine ⟨hClip,?_,?_⟩
  · have hSub : {t | h < |clipFive (M t).value-β*v x|}⊆{t | h < |(M t).value-β*v x|} := by
      intro t ht
      exact lt_of_lt_of_le ht (clipFive_abs_sub_le _ hRef.1 hRef.2)
    exact (measureReal_mono hSub).trans hMedian.2.1
  · intro t
    have hW := (hMedian.2.2.2 t).2
    have hLevel := (countedSixSampleLevel_spec β h HL).2
    have hr := (countedSixSampleLevel_spec β h HL).1
    change (M t).work+(countedSixSampleLevel β h HL).2+6≤_
    change (M t).work≤_ at hW
    dsimp only [r,C] at hW ⊢
    omega

end ProphetSecretary.Analysis
