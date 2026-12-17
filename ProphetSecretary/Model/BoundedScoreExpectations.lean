import ProphetSecretary.Probability.BoundedScoreIntegral
import ProphetSecretary.Probability.NormalizedScoreResponse

/-!
# Uniform fixed-policy score expectations

Bounded reward, duration and maximum observables pair with the same
centered complete score. Their bounds control the fixed-policy scalar
excess derivative uniformly over all admissible policies and instance
sizes.
-/

open MeasureTheory Set Filter
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

lemma RandomizedPolicy.expectedRewardScore_abs_le (π : RandomizedPolicy n) (P : Instance n)
    {H : ℝ} (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0) :
    |π.expectedRewardScore P g|≤H*Real.sqrt (information P.law g) := by
  apply boundedObservable_score_integral_le P π.seedLaw g hg hb hm π.realizedReward π.measurable_realizedReward hH
  simpa only [one_mul,zero_mul,add_zero] using π.scalarPayoff_bound_ae P hH hcap zero_le_one (le_refl (0:ℝ))

lemma RandomizedPolicy.expectedDurationScore_abs_le (π : RandomizedPolicy n) (P : Instance n)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0) :
    |π.expectedDurationScore P g|≤Real.sqrt (information P.law g) := by
  have h := boundedObservable_score_integral_le P π.seedLaw g hg hb hm
    π.realizedDuration π.measurable_realizedDuration zero_le_one (by
      filter_upwards [P.worldTime_mem_unitInterval π.seedLaw π.rule Finset.univ] with ω hω
      change π.realizedDuration ω∈Icc (0:ℝ) 1 at hω
      rw [abs_of_nonneg hω.1]
      exact hω.2)
  change |π.expectedDurationScore P g|≤1*Real.sqrt (information P.law g) at h
  simpa only [one_mul] using h

lemma Instance.expectedMaximumScore_abs_le (P : Instance n) {H : ℝ} (hH : 0≤H)
    (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0) :
    |P.expectedMaximumScore g|≤H*Real.sqrt (information P.law g) := by
  have hProj : MeasurePreserving (fun ω : World n Unit => ω.1) (P.worldLaw (Measure.dirac ())) P.valuesLaw := measurePreserving_fst
  have h := boundedObservable_score_integral_le P (Measure.dirac ()) g hg hb hm
    (fun ω : World n Unit => Instance.maximum ω.1) (Instance.measurable_maximum.comp measurable_fst) hH (by
      filter_upwards [hProj.quasiMeasurePreserving.ae (P.values_bound_ae hcap)] with ω hω
      rw [abs_of_nonneg (Instance.maximum_nonnegative ω.1)]
      exact Instance.maximum_le ω.1 hH hω)
  have he := hProj.hasLaw.integral_comp ((measurable_completeScore hg).mul Instance.measurable_maximum).aestronglyMeasurable
  change (∫ ω : World n Unit,completeScore g ω.1*Instance.maximum ω.1 ∂P.worldLaw (Measure.dirac ()))=P.expectedMaximumScore g at he
  rwa [he] at h

/-- The uniform first derivative bound for `A` in `thm:bayes`. -/
theorem RandomizedPolicy.normalizedScoreResponse_abs_le (π : RandomizedPolicy n) (P : Instance n)
    {H w : ℝ} (hH : 0≤H) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H) (hw : w∈Icc (0:ℝ) 1)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0) :
    |π.normalizedScoreResponse P g w|≤(2*H+1)*Real.sqrt (information P.law g) := by
  have hR := π.expectedRewardScore_abs_le P hH hcap g hg hb hm
  have hT := π.expectedDurationScore_abs_le P g hg hb hm
  have hM := P.expectedMaximumScore_abs_le hH hcap g hg hb hm
  have hc : 1-w∈Icc (0:ℝ) 1 := ⟨by linarith only [hw.2],by linarith only [hw.1]⟩
  have hC : |optimalCompetitiveRatio|≤1 := by
    rw [abs_of_nonneg optimalCompetitiveRatio_nonnegative]
    exact optimalCompetitiveRatio_le_one
  unfold normalizedScoreResponse
  calc
    _ ≤ |w*(π.expectedRewardScore P g-optimalCompetitiveRatio*P.expectedMaximumScore g)|+
        |(1-w)*π.expectedDurationScore P g| := abs_add_le _ _
    _ = w*|π.expectedRewardScore P g-optimalCompetitiveRatio*P.expectedMaximumScore g|+
        (1-w)*|π.expectedDurationScore P g| := by rw [abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_nonneg hc.1]
    _ ≤ |π.expectedRewardScore P g-optimalCompetitiveRatio*P.expectedMaximumScore g|+|π.expectedDurationScore P g| :=
      add_le_add (mul_le_of_le_one_left (abs_nonneg _) hw.2) (mul_le_of_le_one_left (abs_nonneg _) hc.2)
    _ ≤ (|π.expectedRewardScore P g|+|optimalCompetitiveRatio*P.expectedMaximumScore g|)+|π.expectedDurationScore P g| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|π.expectedRewardScore P g|+|P.expectedMaximumScore g|)+|π.expectedDurationScore P g| := by
      rw [abs_mul]
      have hMul : |optimalCompetitiveRatio| * |P.expectedMaximumScore g|≤|P.expectedMaximumScore g| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (abs_nonneg (P.expectedMaximumScore g))
      exact add_le_add (add_le_add le_rfl hMul) le_rfl
    _ ≤ _ := by nlinarith only [hR,hT,hM]

end ProphetSecretary.Model
