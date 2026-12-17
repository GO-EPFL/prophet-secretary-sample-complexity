import ProphetSecretary.Model.DisplayedDelayIntegration
import ProphetSecretary.Model.SelectionDurationAveraging
import ProphetSecretary.Model.DurationResamplingCovariance
import ProphetSecretary.Model.ScoreCoordinateSums
import ProphetSecretary.Probability.CenteredRangeScore

/-!
# Selection-to-duration comparison for the displayed optimizer

The comparison first concerns absolute resampling variations. Increasing
scores and displays then identify those variations with the signed selection
and duration responses.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The full finite-instance variation comparison, with an explicit
continuation constant and terminal-window loss. -/
theorem Instance.displayed_selection_duration_variation (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j,Measurable (f j))
    (hn : ∀ j,∀ᵐ x ∂P.law j,0≤f j x)
    {cap w c s : ℝ} (hcap0 : 0≤cap)
    (hcap : ∀ j,∀ᵐ x ∂(P.mapValues f hf hn).law j,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s) (hs1 : s≤1)
    (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y) (hyB : ∀ a,y a∈Icc (0:ℝ) 1) :
    let Q := P.mapValues f hf hn
    let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
    (c*s^2/(2*(c+2*w*cap)))*
      ((∫ z,π.rule.resamplingSelectionVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))-
        2*s*(∫ a,y a ∂P.law i))≤
      ∫ z,π.rule.resamplingDurationVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i) := by
  let Q := P.mapValues f hf hn
  let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
  apply π.rule.selectionDurationComparison_of_fixedClock π.measurable_rule P i y hy hyB hs.le hs1
    (by positivity : 0≤c*s^2/(2*(c+2*w*cap)))
  intro t ht0 hts
  exact P.displayed_fixedClock_duration_comparison f hf hn hcap0 hcap hw hc hs ht0 hts i y hy hyB

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

/-- Increasing displays and scores identify the two absolute variations with
the coordinate selection and duration covariances. -/
theorem Instance.displayed_score_coordinate_comparison (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j,Measurable (f j)) (hfM : ∀ j,Monotone (f j))
    (hn : ∀ j,∀ᵐ x ∂P.law j,0≤f j x)
    {cap w c s : ℝ} (hcap0 : 0≤cap)
    (hcap : ∀ j,∀ᵐ x ∂(P.mapValues f hf hn).law j,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s) (hs1 : s≤1)
    (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y)
    (hyB : ∀ a,y a∈Icc (0:ℝ) 1) (hyM : Monotone y) :
    let Q := P.mapValues f hf hn
    let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
    let g := fun x => (∫ a,y a ∂P.law i)-y x
    (c*s^2/(2*(c+2*w*cap)))*
      (-(∫ ω : World n Unit,g (ω.1 i)*(if π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0)
        ∂P.worldLaw (Measure.dirac ()))-s*(∫ a,y a ∂P.law i))≤
      ∫ ω : World n Unit,g (ω.1 i)*π.rule.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()) := by
  let Q := P.mapValues f hf hn
  let hQ := Q.integrable_maximum_of_bounded hcap
  let π := (Q.valuePolicy hQ hw.le hc.le).pullbackValuesIndexed f hf
  let θ := fun (_ : Unit) A t j => Q.valueThreshold w c A t j
  let ρ := (thresholdPolicy θ).pullbackValuesBy id (fun _ => f)
  let g := fun x => (∫ a,y a ∂P.law i)-y x
  have hRule : π.rule=ρ := rfl
  have hθ : (thresholdPolicy θ).IsMeasurable := Q.valueThreshold_policy_isMeasurable hQ hw.le hc.le
  have hyAbs : ∀ a,|y a|≤1 := fun a => by rw [abs_of_nonneg (hyB a).1]; exact (hyB a).2
  have hD := thresholdPolicy.display_duration_resampling_covariance θ hθ f hf hfM P (Measure.dirac ()) i y hy hyAbs hyM
  have hA := thresholdPolicy.display_selection_resampling_covariance θ hθ f hf hfM P (Measure.dirac ()) i y hy hyAbs hyM
  have hDEq : (∫ z,ρ.resamplingDurationVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))=
      2*(∫ ω : World n Unit,g (ω.1 i)*ρ.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ())) := by
    dsimp only at hD
    rw [← hD]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      have hseed : z.1.2.2=() := Subsingleton.elim _ _
      dsimp only
      rw [hseed]
      rfl
  have hAEq : (∫ z,ρ.resamplingSelectionVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))=
      -2*(∫ ω : World n Unit,g (ω.1 i)*(if ρ.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0)
        ∂P.worldLaw (Measure.dirac ())) := by
    dsimp only at hA
    simp only [Instance.replaceValue] at hA
    have hLeft : (∫ z,ρ.resamplingSelectionVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))=
      ∫ z : World n Unit×ℝ,|y (z.1.1 i)-y z.2| *
        |(if ρ.ActualSelects z.1.2.2 Finset.univ z.1.1 z.1.2.1 i then (1:ℝ) else 0)-
          (if ρ.ActualSelects z.1.2.2 Finset.univ (Function.update z.1.1 i z.2) z.1.2.1 i then 1 else 0)|
        ∂(P.worldLaw (Measure.dirac ())).prod (P.law i) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        have hseed : z.1.2.2=() := Subsingleton.elim _ _
        dsimp only
        rw [hseed]
        rfl
    change (∫ z : World n Unit×ℝ,|y (z.1.1 i)-y z.2| *
      |(if ρ.ActualSelects z.1.2.2 Finset.univ z.1.1 z.1.2.1 i then (1:ℝ) else 0)-
        (if ρ.ActualSelects z.1.2.2 Finset.univ (Function.update z.1.1 i z.2) z.1.2.1 i then 1 else 0)|
      ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))=
      2*(∫ ω : World n Unit,(y (ω.1 i)-(∫ a,y a ∂P.law i))*
        (if ρ.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0)
        ∂P.worldLaw (Measure.dirac ())) at hA
    rw [hLeft,hA]
    have he : (fun ω : World n Unit => (y (ω.1 i)-(∫ a,y a ∂P.law i))*
        (if ρ.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0))=
      fun ω => -(g (ω.1 i)*(if ρ.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0)) := by
      funext ω
      dsimp only [g]
      ring
    rw [he,integral_neg]
    ring
  have hComp := P.displayed_selection_duration_variation f hf hn hcap0 hcap hw hc hs hs1 i y hy hyB
  change (c*s^2/(2*(c+2*w*cap)))*
    ((∫ z,π.rule.resamplingSelectionVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))-
      2*s*(∫ a,y a ∂P.law i))≤
    ∫ z,π.rule.resamplingDurationVariation i y z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i) at hComp
  rw [hRule,hAEq,hDEq] at hComp
  change (c*s^2/(2*(c+2*w*cap)))*
    (-(∫ ω : World n Unit,g (ω.1 i)*(if ρ.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0)
      ∂P.worldLaw (Measure.dirac ()))-s*(∫ a,y a ∂P.law i))≤
    ∫ ω : World n Unit,g (ω.1 i)*ρ.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ())
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp
  convert hComp using 1 <;> first | rfl | ring

end ProphetSecretary.Model

namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

/-- The summed finite selection-to-duration response, with the coefficient
and terminal error both explicit and independent of the number of offers. -/
theorem Instance.displayed_score_selection_duration (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j,Measurable (f j)) (hfM : ∀ j,Monotone (f j))
    (hn : ∀ j,∀ᵐ x ∂P.law j,0≤f j x)
    {cap w c s : ℝ} (hcap0 : 0≤cap)
    (hcap : ∀ j,∀ᵐ x ∂(P.mapValues f hf hn).law j,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s) (hs1 : s≤1)
    (y : Fin n → ℝ → ℝ) (hy : ∀ i,Measurable (y i))
    (hyB : ∀ i a,y i a∈Icc (0:ℝ) 1) (hyM : ∀ i,Monotone (y i)) :
    let Q := P.mapValues f hf hn
    let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
    let g := fun i x => (∫ a,y i a ∂P.law i)-y i x
    (c*s^2/(2*(c+2*w*cap)))*(-π.selectedResponse P g-s*(∑ i,∫ a,y i a ∂P.law i))≤
      π.expectedDurationScore P g := by
  let Q := P.mapValues f hf hn
  let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
  let g := fun i x => (∫ a,y i a ∂P.law i)-y i x
  have hg : ∀ i,Measurable (g i) := fun i => measurable_const.sub (hy i)
  have hb : ∀ i x,|g i x|≤1 := by
    intro i x
    have hm := integral_mem_range (P.law i) (hy i) (hyB i)
    exact abs_le.mpr ⟨by linarith only [hm.1,(hyB i x).2],by linarith only [hm.2,(hyB i x).1]⟩
  have hD := π.durationScore_eq_sum_coordinates P g hg hb
  have hA := π.selectedResponse_eq_sum_coordinates P g hg hb
  change π.expectedDurationScore P g=∑ i,∫ ω : World n Unit,
    g i (ω.1 i)*π.rule.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()) at hD
  change π.selectedResponse P g=∑ i,∫ ω : World n Unit,g i (ω.1 i)*
    (if π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0) ∂P.worldLaw (Measure.dirac ()) at hA
  have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    P.displayed_score_coordinate_comparison f hf hfM hn hcap0 hcap hw hc hs hs1 i (y i) (hy i) (hyB i) (hyM i))
  change (∑ i,(c*s^2/(2*(c+2*w*cap)))*
    (-(∫ ω : World n Unit,g i (ω.1 i)*(if π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then (1:ℝ) else 0)
      ∂P.worldLaw (Measure.dirac ()))-s*(∫ a,y i a ∂P.law i)))≤
    ∑ i,∫ ω : World n Unit,g i (ω.1 i)*π.rule.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw (Measure.dirac ()) at hSum
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,← hA,← hD] at hSum
  exact hSum

end ProphetSecretary.Model
