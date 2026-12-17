import ProphetSecretary.Model.CandidatePrefixSelection

/-!
# A mean duration gap on candidate-selection disagreement

After a shared observed prefix, the accepting execution stops at the candidate.
The rejecting execution follows its canonical independent continuation.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The fixed-prefix, fresh-future comparison underlying selection-to-duration. -/
theorem Instance.canonical_candidate_disagreement_delay (P : Instance n)
    {cap w c s : ℝ} (hcap0 : 0≤cap) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s)
    (i : Fin n) (x u : Fin n → ℝ) (hu0 : ∀ j,0≤u j) (hu : Function.Injective u)
    (hts : u i≤1-s) (a b : ℝ)
    (hSelect : (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule.ActualSelects
      () Finset.univ (Function.update x i b) u i)
    (hNo : ¬(P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule.ActualSelects
      () Finset.univ (Function.update x i a) u i) :
    let π := (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule
    let τ := fun v z => π.stoppingTime () Finset.univ
      (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).1
      (Function.update (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).2.1 i (u i))
    c*s^2/(2*(c+2*w*cap))≤∫ z : Fin n → ℝ×ℝ,|τ a z-τ b z| ∂P.offerPairsLaw := by
  let hP := P.integrable_maximum_of_bounded hcap
  let π := P.valuePolicy hP hw.le hc.le
  let τ : ℝ → (Fin n → ℝ×ℝ) → ℝ := fun v z => π.rule.stoppingTime () Finset.univ
    (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).1
    (Function.update (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).2.1 i (u i))
  have ht : u i<1 := by linarith only [hts,hs]
  have hM (v : ℝ) : Measurable (τ v) := by
    have hR : Measurable (fun z : Fin n → ℝ×ℝ =>
        refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)) :=
      (P.refreshWorldOffers_measurePreserving (Measure.dirac ()) i (hu0 i) ht).measurable.comp
        (measurable_const.prodMk measurable_id)
    apply π.rule.measurable_stoppingTime π.measurable_rule measurable_const
    · intro j
      exact (measurable_pi_apply j).comp (measurable_fst.comp hR)
    · intro j
      by_cases hji : j=i
      · simpa only [hji,Function.update_self] using (measurable_const : Measurable (fun _ : Fin n → ℝ×ℝ => u i))
      · simpa only [Function.update_of_ne hji,Function.comp_def] using
          (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hR))
  have hI (v : ℝ) : Integrable (τ v) P.offerPairsLaw := by
    apply Integrable.of_bound (hM v).aestronglyMeasurable 1
    filter_upwards [P.offerPairs_clocks_positive] with z hz
    have hn := refreshWorldOffers_clocks_nonnegative i (hu0 i) ht.le (Function.update x i v) u hu0 z (fun j => (hz j).le)
    rw [Real.norm_eq_abs,abs_of_nonneg (π.rule.stoppingTime_nonneg _ _ _ _ hn)]
    exact π.rule.stoppingTime_le_one _ _ _ _
  have hReject := thresholdPolicy.candidate_disagreement_rejected_prefix
    (fun (_ : Unit) A t j => P.valueThreshold w c A t j) () x u i a b hu hSelect hNo
  have hLower := P.canonical_refreshed_candidate_duration_floor hcap0 hcap hw hc hs
    (hu0 i) hts i (Function.update x i a) u (by simpa only [Instance.valuePolicy] using hReject)
  have hDiff : Integrable (fun z => |τ a z-τ b z|) P.offerPairsLaw := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hI a).sub (hI b)).norm
  have hCompare := integral_mono_ae ((hI a).sub (integrable_const (u i))) hDiff
    (show ∀ᵐ z ∂P.offerPairsLaw,τ a z-u i≤|τ a z-τ b z| by
      filter_upwards [P.offerPairs_clocks_positive] with z hz
      have hNoTie : ∀ j,j≠i → u j≠u i := fun j hj he => hj (hu he)
      have hSel := (π.rule.actualSelects_candidate_refresh_iff () i ht
        (Function.update x i b) u hNoTie z hz).mpr
        (by simpa only [Function.update_eq_self] using hSelect)
      have hTime : τ b z=u i := hSel.1.2.symm.trans (Function.update_self _ _ _)
      rw [hTime]
      exact le_abs_self _)
  exact hLower.trans hCompare

end ProphetSecretary.Model
