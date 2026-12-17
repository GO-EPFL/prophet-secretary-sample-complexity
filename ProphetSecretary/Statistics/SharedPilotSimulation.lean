import ProphetSecretary.Statistics.SharedPilotFixedResponse
import ProphetSecretary.Model.PolicySeedTransport
import ProphetSecretary.Statistics.SharedPilotLearner

/-!
# Fresh raw blocks simulate a fixed outer response

For fixed cutoff and positive scale, independent raw inner samples and their
independent tags map to the bounded learner's actual training law. Online tags
remain a separate factor and the bounded learner retains its own seed.
-/

open MeasureTheory Set Filter
open scoped Classical NNReal
namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model
variable {n : ℕ}

abbrev FreshInput (m : ℕ) (L : Learner n (2*m)) :=
  (Reservoir n (2*m) × (Fin (2*m) → Fin n → ℝ)) × ((Fin n → ℝ) × L.Seed)

noncomputable def freshInputLaw (P : Instance n) (m : ℕ) (L : Learner n (2*m)) : Measure (FreshInput m L) :=
  ((P.reservoirLaw (2*m)).prod (outerTagRowsLaw n (2*m))).prod ((Instance.clocksLaw n).prod L.seedLaw)

instance freshInputLaw_probability (P : Instance n) (m : ℕ) (L : Learner n (2*m)) :
    IsProbabilityMeasure (freshInputLaw P m L) := by unfold freshInputLaw;infer_instance

noncomputable def fixedSeedMap (m : ℕ) (t : ℝ × ℝ) (H : ℝ) (L : Learner n (2*m))
    (p : FreshInput m L) : (Fin n → ℝ) × (Reservoir n (2*m) × L.Seed) :=
  (p.2.1,(transformedReservoir t H p.1,p.2.2))

lemma fixedSeedMap_measurePreserving (P : Instance n) (m : ℕ) (_hm : 0<m)
    (t : ℝ × ℝ) (H : ℝ≥0) (L : Learner n (2*m)) :
    MeasurePreserving (fixedSeedMap m t H L) (freshInputLaw P m L)
      ((fixedLiftedResponse P t H L).taggedRetainedPullback t).seedLaw := by
  let μ := (P.reservoirLaw (2*m)).prod (outerTagRowsLaw n (2*m))
  let ν := Instance.clocksLaw n
  letI : IsProbabilityMeasure μ := by dsimp [μ];infer_instance
  have h0 := (measurePreserving_prodAssoc μ ν L.seedLaw).symm
    (MeasurableEquiv.prodAssoc : (((Reservoir n (2*m) × (Fin (2*m) → Fin n → ℝ)) × (Fin n → ℝ)) × L.Seed) ≃ᵐ
      ((Reservoir n (2*m) × (Fin (2*m) → Fin n → ℝ)) × ((Fin n → ℝ) × L.Seed)))
  have h1 := (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (MeasurePreserving.id L.seedLaw)
  have h2 := measurePreserving_prodAssoc ν μ L.seedLaw
  let Q := transformedInstance P t H
  have hFresh : MeasurePreserving (transformedReservoir (n:=n) (m:=2*m) t H) μ (Q.reservoirLaw (2*m)) :=
    transformedReservoir_measurePreserving P (2*m) t H
  have h3 := (MeasurePreserving.id ν).prod (hFresh.prod (MeasurePreserving.id L.seedLaw))
  exact h3.comp (h2.comp (h1.comp h0))

noncomputable def fixedTransplantedResponse (P : Instance n) (m : ℕ) (hm : 0<m)
    (t : ℝ × ℝ) (H : ℝ≥0) (L : Learner n (2*m)) : RandomizedPolicy n :=
  ((fixedLiftedResponse P t H L).taggedRetainedPullback t).pullbackSeed
    (freshInputLaw P m L) (fixedSeedMap m t H L)
      (fixedSeedMap_measurePreserving P m hm t H L).measurable

lemma fixedTransplantedResponse_expectedReward (P : Instance n) (m : ℕ) (hm : 0<m)
    (t : ℝ × ℝ) (H : ℝ≥0) (L : Learner n (2*m)) :
    (fixedTransplantedResponse P m hm t H L).expectedReward P=
      ((fixedLiftedResponse P t H L).taggedRetainedPullback t).expectedReward P :=
  ((fixedLiftedResponse P t H L).taggedRetainedPullback t).pullbackSeed_expectedReward
    _ _ _ (fixedSeedMap_measurePreserving P m hm t H L) P

noncomputable def fixedRawResponse (P : Instance n) (m : ℕ)
    (t : ℝ × ℝ) (H : ℝ≥0) (L : Learner n (2*m)) : RandomizedPolicy n where
  Seed := FreshInput m L
  seedLaw := freshInputLaw P m L
  rule := L.policy.pullbackValuesBy
    (fun p => (transformedReservoir t H p.1,p.2.2))
    (fun p i x => unitDisplay H (retainAboveTag t (x,p.2.1 i)))
  measurable_rule := by
    have hInput : Measurable (fun p : FreshInput m L => ((t,(H:ℝ)),p.1)) := measurable_const.prodMk measurable_fst
    have hTraining : Measurable (fun p : FreshInput m L => transformedReservoir t H p.1) := by
      simpa only [Function.comp_def] using (measurable_transformedReservoir (n:=n) (q:=2*m)).comp hInput
    apply L.policy.pullbackValuesBy_isMeasurable L.policy_isMeasurable _
      (hTraining.prodMk (measurable_snd.comp measurable_snd))
    intro i
    have hTag : Measurable (fun p : FreshInput m L × ℝ => p.1.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hRet : Measurable (fun p : FreshInput m L × ℝ => retainAboveTag t (p.2,p.1.2.1 i)) :=
      measurable_retainAboveTag.comp (measurable_const.prodMk (measurable_snd.prodMk hTag))
    exact measurable_unitDisplay.comp (measurable_const.prodMk hRet)

lemma fixedRawResponse_action (P : Instance n) (m : ℕ) (hm : 0<m)
    (t : ℝ × ℝ) (H : ℝ≥0) (hH : (0:ℝ)<H) (L : Learner n (2*m))
    (p : FreshInput m L) (D : Finset (Fin n)) (x u : Fin n → ℝ) (hx : ∀ i, 0≤x i) (j : Fin n) :
    (fixedRawResponse P m t H L).rule.action p D x u j=
      (fixedTransplantedResponse P m hm t H L).rule.action p D x u j := by
  change (L.policy.pullbackValuesBy
      (fun p : FreshInput m L => (transformedReservoir t H p.1,p.2.2))
      (fun p i v => unitDisplay H (retainAboveTag t (v,p.2.1 i)))).action p D x u j=
    (((L.policy.pullbackValues ((1/(H:ℝ))*·)).pullbackValues (capValue H)).pullbackValuesBy
      Prod.snd (fun (r : (Fin n → ℝ) × (Reservoir n (2*m) × L.Seed)) i v => retainAboveTag t (v,r.1 i))).action
        (p.2.1,(transformedReservoir t H p.1,p.2.2)) D x u j
  simp only [Policy.pullbackValuesBy_action,Policy.pullbackValues_action,Function.comp_def]
  congr 1
  funext i
  rw [unitDisplay_eq_cap H hH (retainAboveTag_nonneg t _ (hx i))]

lemma fixedRawResponse_reward (P : Instance n) (m : ℕ) (hm : 0<m)
    (t : ℝ × ℝ) (H : ℝ≥0) (hH : (0:ℝ)<H) (L : Learner n (2*m))
    (p : FreshInput m L) (D : Finset (Fin n)) (x u : Fin n → ℝ) (hx : ∀ i, 0≤x i) :
    (fixedRawResponse P m t H L).rule.reward p D x u=
      (fixedTransplantedResponse P m hm t H L).rule.reward p D x u := by
  have hAcc : (fixedRawResponse P m t H L).rule.accepted p D x u=
      (fixedTransplantedResponse P m hm t H L).rule.accepted p D x u := by
    ext i
    simp only [Policy.mem_accepted,fixedRawResponse_action P m hm t H hH L p D x u hx i]
  have hStop : (fixedRawResponse P m t H L).rule.stoppingTime p D x u=
      (fixedTransplantedResponse P m hm t H L).rule.stoppingTime p D x u := by
    simp only [Policy.stoppingTime,Policy.stopTimes,hAcc]
  have hSel (i : Fin n) : (fixedRawResponse P m t H L).rule.ActualSelects p D x u i ↔
      (fixedTransplantedResponse P m hm t H L).rule.ActualSelects p D x u i := by
    simp only [Policy.ActualSelects,Policy.Selects,hAcc,hStop]
  unfold Policy.reward
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (fixedRawResponse P m t H L).rule.ActualSelects p D x u i
  · simp only [if_pos hi,if_pos ((hSel i).mp hi)]
  · simp only [if_neg hi,if_neg (fun h => hi ((hSel i).mpr h))]

/-- The actual raw fresh-block policy has the ideal normalized response's reward. -/
lemma fixedRawResponse_expectedReward (P : Instance n) (m : ℕ) (hm : 0<m)
    (t : ℝ × ℝ) (H : ℝ≥0) (hH : (0:ℝ)<H) (L : Learner n (2*m)) :
    (fixedRawResponse P m t H L).expectedReward P=
      ((fixedLiftedResponse P t H L).taggedRetainedPullback t).expectedReward P := by
  rw [←fixedTransplantedResponse_expectedReward P m hm t H L]
  apply integral_congr_ae
  have hX := (measurePreserving_fst (μ:=P.valuesLaw) (ν:=(Instance.clocksLaw n).prod (freshInputLaw P m L))).quasiMeasurePreserving.ae P.ae_nonnegative
  filter_upwards [hX] with ω hω
  exact fixedRawResponse_reward P m hm t H hH L ω.2.2 Finset.univ ω.1 ω.2.1 hω

end ProphetSecretary.Statistics.SharedPilot
