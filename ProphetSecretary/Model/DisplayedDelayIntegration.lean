import ProphetSecretary.Model.CandidateDurationComparison

/-!
# The fresh-future floor at a fixed candidate clock

The independent raw resample is retained while the displayed optimizer's
conditional delay is integrated over all future offers.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

theorem Instance.displayed_fixedClock_delay_ae (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j,Measurable (f j))
    (hn : ∀ j,∀ᵐ x ∂P.law j,0≤f j x)
    {cap w c s t : ℝ} (hcap0 : 0≤cap)
    (hcap : ∀ j,∀ᵐ x ∂(P.mapValues f hf hn).law j,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s) (ht0 : 0≤t) (hts : t≤1-s) (i : Fin n) :
    let Q := P.mapValues f hf hn
    let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
    ∀ᵐ z : World n Unit×ℝ ∂(P.worldLaw (Measure.dirac ())).prod (P.law i),
      π.rule.candidateSelectionIndicator i t z.1≠π.rule.candidateValueSelectionIndicator i t z →
      c*s^2/(2*(c+2*w*cap))≤∫ ξ,
        π.rule.candidateDurationDifference i t (refreshCandidateValuePair i t (z,ξ)) ∂P.offerPairsLaw := by
  let Q := P.mapValues f hf hn
  let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
  have hClk := (measurePreserving_fst (μ:=P.worldLaw (Measure.dirac ())) (ν:=P.law i)).quasiMeasurePreserving.ae
    (P.world_clocks_mem_unitInterval (Measure.dirac ()))
  have hDistinct := (measurePreserving_fst (μ:=P.worldLaw (Measure.dirac ())) (ν:=P.law i)).quasiMeasurePreserving.ae
    (P.world_updated_clocks_distinct_ae (Measure.dirac ()) i t)
  filter_upwards [hClk,hDistinct] with z hunit hdistinct
  intro hDis
  change c*s^2/(2*(c+2*w*cap))≤∫ ξ,
    π.rule.candidateDurationDifference i t (refreshCandidateValuePair i t (z,ξ)) ∂P.offerPairsLaw
  let u := Function.update z.1.2.1 i t
  change (if π.rule.ActualSelects () Finset.univ z.1.1 u i then (1:ℝ) else 0)≠
    (if π.rule.ActualSelects () Finset.univ (Function.update z.1.1 i z.2) u i then 1 else 0) at hDis
  have hui : u i=t := Function.update_self _ _ _
  have hu0 : ∀ j,0≤u j := by
    intro j
    by_cases hji : j=i
    · simpa only [u,hji,Function.update_self] using ht0
    · simpa only [u,Function.update_of_ne hji] using (hunit j).1
  have hu : Function.Injective u := hdistinct
  have htime : u i≤1-s := hui ▸ hts
  have ht : t<1 := by linarith only [hts,hs]
  by_cases hBase : π.rule.ActualSelects () Finset.univ z.1.1 u i
  · have hNo : ¬π.rule.ActualSelects () Finset.univ (Function.update z.1.1 i z.2) u i := by
      intro h
      exact hDis (by simp only [if_pos hBase,if_pos h])
    have hLow := P.displayed_candidate_disagreement_delay f hf hn hcap0 hcap hw hc hs i z.1.1 u hu0 hu htime
      z.2 (z.1.1 i) (by simpa only [Function.update_eq_self] using hBase) hNo
    change c*s^2/(2*(c+2*w*cap))≤∫ ξ,
      |π.rule.refreshedCandidateDuration i (u i) (Instance.replaceClock i (z.1,t)) z.2 ξ-
        π.rule.refreshedCandidateDuration i (u i) (Instance.replaceClock i (z.1,t)) (z.1.1 i) ξ|
      ∂P.offerPairsLaw at hLow
    rw [hui] at hLow
    simp_rw [π.rule.refreshedCandidateDuration_forceClock] at hLow
    simp_rw [π.rule.candidateDurationDifference_refresh_eq]
    simpa only [abs_sub_comm] using hLow
  · have hYes : π.rule.ActualSelects () Finset.univ (Function.update z.1.1 i z.2) u i := by
      by_contra hNo
      exact hDis (by simp only [if_neg hBase,if_neg hNo])
    have hLow := P.displayed_candidate_disagreement_delay f hf hn hcap0 hcap hw hc hs i z.1.1 u hu0 hu htime
      (z.1.1 i) z.2 hYes (by simpa only [Function.update_eq_self] using hBase)
    change c*s^2/(2*(c+2*w*cap))≤∫ ξ,
      |π.rule.refreshedCandidateDuration i (u i) (Instance.replaceClock i (z.1,t)) (z.1.1 i) ξ-
        π.rule.refreshedCandidateDuration i (u i) (Instance.replaceClock i (z.1,t)) z.2 ξ|
      ∂P.offerPairsLaw at hLow
    rw [hui] at hLow
    simp_rw [π.rule.refreshedCandidateDuration_forceClock] at hLow
    simpa only [π.rule.candidateDurationDifference_refresh_eq] using hLow

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The actual displayed optimizer satisfies the weighted comparison at every
deterministic early candidate time. -/
theorem Instance.displayed_fixedClock_duration_comparison (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j,Measurable (f j))
    (hn : ∀ j,∀ᵐ x ∂P.law j,0≤f j x)
    {cap w c s t : ℝ} (hcap0 : 0≤cap)
    (hcap : ∀ j,∀ᵐ x ∂(P.mapValues f hf hn).law j,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s) (ht0 : 0≤t) (hts : t≤1-s)
    (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y) (hyB : ∀ a,y a∈Icc (0:ℝ) 1) :
    let Q := P.mapValues f hf hn
    let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
    (c*s^2/(2*(c+2*w*cap)))*
      (∫ z,π.rule.candidateDisagreementWeight i y t z ∂(P.worldLaw (Measure.dirac ())).prod (P.law i))≤
      ∫ z : World n Unit×ℝ,|y (z.1.1 i)-y z.2| * π.rule.candidateDurationDifference i t z
        ∂(P.worldLaw (Measure.dirac ())).prod (P.law i) := by
  let Q := P.mapValues f hf hn
  let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
  exact π.rule.candidateDurationComparison_of_delay π.measurable_rule P i y hy hyB ht0
    (by linarith only [hts,hs]) (P.displayed_fixedClock_delay_ae f hf hn hcap0 hcap hw hc hs ht0 hts i)

/-- A coefficient and cap bound gives a common explicit continuation floor. -/
lemma normalized_continuation_floor {cap w c α s : ℝ} (hcap : 1≤cap)
    (hw : 0<w) (hc : 0<c) (hαc : α≤c) (hsum : w+c=1) :
    α*s^2/(4*cap)≤c*s^2/(2*(c+2*w*cap)) := by
  have hcap0 : 0<cap := zero_lt_one.trans_le hcap
  have hden : 0<c+2*w*cap := by positivity
  have hdenB : 2*(c+2*w*cap)≤4*cap := by
    have hProd : 0≤c*(2*cap-1) := mul_nonneg hc.le (by linarith only [hcap])
    nlinarith only [hProd,congrArg (fun a => a*(2*cap)) hsum]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαc (sq_nonneg s)) (by positivity))
  exact div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg s)) (mul_pos (by norm_num) hden) hdenB

end ProphetSecretary.Model
