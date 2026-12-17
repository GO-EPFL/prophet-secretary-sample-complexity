import ProphetSecretary.Model.CandidateDurationDisagreement
import ProphetSecretary.Probability.MappedOfferRefresh

/-!
# Candidate disagreement for a displayed-instance optimizer

Fresh future displays have their pushed-forward product law. The original
candidate values remain explicit and need no inverse display transformation.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The conditional duration floor for an actual pulled-back canonical rule. -/
theorem Instance.displayed_candidate_disagreement_delay (P : Instance n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j,Measurable (f j))
    (hn : ∀ j,∀ᵐ x ∂P.law j,0≤f j x)
    {cap w c s : ℝ} (hcap0 : 0≤cap)
    (hcap : ∀ j,∀ᵐ x ∂(P.mapValues f hf hn).law j,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s)
    (i : Fin n) (x u : Fin n → ℝ) (hu0 : ∀ j,0≤u j) (hu : Function.Injective u)
    (hts : u i≤1-s) (a b : ℝ)
    (hSelect :
      (((P.mapValues f hf hn).valuePolicy ((P.mapValues f hf hn).integrable_maximum_of_bounded hcap)
        hw.le hc.le).pullbackValuesIndexed f hf).rule.ActualSelects
          () Finset.univ (Function.update x i b) u i)
    (hNo : ¬
      (((P.mapValues f hf hn).valuePolicy ((P.mapValues f hf hn).integrable_maximum_of_bounded hcap)
        hw.le hc.le).pullbackValuesIndexed f hf).rule.ActualSelects
          () Finset.univ (Function.update x i a) u i) :
    let Q := P.mapValues f hf hn
    let π := (Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le).pullbackValuesIndexed f hf
    let τ := fun v z => π.rule.stoppingTime () Finset.univ
      (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).1
      (Function.update (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).2.1 i (u i))
    c*s^2/(2*(c+2*w*cap))≤∫ z : Fin n → ℝ×ℝ,|τ a z-τ b z| ∂P.offerPairsLaw := by
  let Q := P.mapValues f hf hn
  let π := Q.valuePolicy (Q.integrable_maximum_of_bounded hcap) hw.le hc.le
  let X := fun j => f j (x j)
  let τ : ℝ → (Fin n → ℝ×ℝ) → ℝ := fun v z => π.rule.stoppingTime () Finset.univ
    (refreshWorldOffers i (u i) (((Function.update X i v),u,()),z)).1
    (Function.update (refreshWorldOffers i (u i) (((Function.update X i v),u,()),z)).2.1 i (u i))
  have hS : π.rule.ActualSelects () Finset.univ (Function.update X i (f i b)) u i := by
    simpa only [RandomizedPolicy.pullbackValuesIndexed,Policy.pullbackValuesBy_actualSelects_iff,
      id_eq,transform_update_candidate] using hSelect
  have hN : ¬π.rule.ActualSelects () Finset.univ (Function.update X i (f i a)) u i := by
    simpa only [RandomizedPolicy.pullbackValuesIndexed,Policy.pullbackValuesBy_actualSelects_iff,
      id_eq,transform_update_candidate] using hNo
  have hLower := Q.canonical_candidate_disagreement_delay hcap0 hcap hw hc hs i X u hu0 hu hts
    (f i a) (f i b) hS hN
  have ht : u i<1 := by linarith only [hts,hs]
  have hM (v : ℝ) : Measurable (τ v) := by
    have hR : Measurable (fun z : Fin n → ℝ×ℝ =>
        refreshWorldOffers i (u i) (((Function.update X i v),u,()),z)) :=
      (Q.refreshWorldOffers_measurePreserving (Measure.dirac ()) i (hu0 i) ht).measurable.comp
        (measurable_const.prodMk measurable_id)
    apply π.rule.measurable_stoppingTime π.measurable_rule measurable_const
    · intro j
      exact (measurable_pi_apply j).comp (measurable_fst.comp hR)
    · intro j
      by_cases hji : j=i
      · simpa only [hji,Function.update_self] using (measurable_const : Measurable (fun _ : Fin n → ℝ×ℝ => u i))
      · simpa only [Function.update_of_ne hji,Function.comp_def] using
          (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hR))
  have hDiff : Measurable (fun z => |τ (f i a) z-τ (f i b) z|) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hM (f i a)).sub (hM (f i b))).norm
  have hEq : (∫ z : Fin n → ℝ×ℝ,|τ (f i a) (mapOfferPairs f z)-τ (f i b) (mapOfferPairs f z)| ∂P.offerPairsLaw)=
      ∫ z : Fin n → ℝ×ℝ,|τ (f i a) z-τ (f i b) z| ∂Q.offerPairsLaw :=
    (P.mapOfferPairs_measurePreserving f hf hn).hasLaw.integral_comp hDiff.aestronglyMeasurable
  change c*s^2/(2*(c+2*w*cap))≤∫ z : Fin n → ℝ×ℝ,|τ (f i a) z-τ (f i b) z| ∂Q.offerPairsLaw at hLower
  rw [← hEq] at hLower
  let σ := π.pullbackValuesIndexed f hf
  let T : ℝ → (Fin n → ℝ×ℝ) → ℝ := fun v z => σ.rule.stoppingTime () Finset.univ
    (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).1
    (Function.update (refreshWorldOffers i (u i) (((Function.update x i v),u,()),z)).2.1 i (u i))
  change c*s^2/(2*(c+2*w*cap))≤∫ z : Fin n → ℝ×ℝ,|T a z-T b z| ∂P.offerPairsLaw
  have hT (v : ℝ) (z : Fin n → ℝ×ℝ) : T v z=τ (f i v) (mapOfferPairs f z) := by
    have he := π.rule.display_candidate_refreshed_duration f () i (u i) (Function.update x i v) u z
    rw [transform_update_candidate] at he
    exact he
  simp_rw [hT]
  exact hLower

end ProphetSecretary.Model
