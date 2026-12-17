import ProphetSecretary.Model.CandidatePrefixSelection
import ProphetSecretary.Probability.CandidateRefreshIntegration
import ProphetSecretary.Probability.CandidateTimeValue

/-!
# Candidate selection variation as an observed-prefix weight

The weight retains both raw candidate values and uses a deterministic candidate
clock. Refreshing all future offers leaves it unchanged.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Policy.candidateSelectionIndicator (π : Policy Unit n) (i : Fin n) (t : ℝ)
    (ω : World n Unit) : ℝ :=
  if π.ActualSelects () Finset.univ ω.1 (Function.update ω.2.1 i t) i then 1 else 0

noncomputable def Policy.candidateValueSelectionIndicator (π : Policy Unit n) (i : Fin n) (t : ℝ)
    (z : World n Unit×ℝ) : ℝ :=
  if π.ActualSelects () Finset.univ (Function.update z.1.1 i z.2)
    (Function.update z.1.2.1 i t) i then 1 else 0

noncomputable def Policy.candidateDisagreementWeight (π : Policy Unit n) (i : Fin n)
    (y : ℝ → ℝ) (t : ℝ) (z : World n Unit×ℝ) : ℝ :=
  |y (z.1.1 i)-y z.2| * |π.candidateSelectionIndicator i t z.1-
    π.candidateValueSelectionIndicator i t z|

lemma Policy.candidateSelectionIndicator_refresh (π : Policy Unit n) (i : Fin n)
    {t : ℝ} (ht : t<1) (ω : World n Unit) (hNoTie : ∀ j,j≠i → ω.2.1 j≠t)
    (z : Fin n → ℝ×ℝ) (hz : ∀ j,0<(z j).2) :
    π.candidateSelectionIndicator i t (refreshWorldOffers i t (ω,z))=
      π.candidateSelectionIndicator i t ω := by
  have h := π.actualSelects_candidate_refresh_iff () i ht ω.1 ω.2.1 hNoTie z hz
  simp only [Policy.candidateSelectionIndicator,h]

lemma Policy.candidateValueSelectionIndicator_refresh (π : Policy Unit n) (i : Fin n)
    {t : ℝ} (ht : t<1) (ω : World n Unit×ℝ) (hNoTie : ∀ j,j≠i → ω.1.2.1 j≠t)
    (z : Fin n → ℝ×ℝ) (hz : ∀ j,0<(z j).2) :
    π.candidateValueSelectionIndicator i t (refreshCandidateValuePair i t (ω,z))=
      π.candidateValueSelectionIndicator i t ω := by
  have h := π.actualSelects_candidate_refresh_iff () i ht (Function.update ω.1.1 i ω.2) ω.1.2.1 hNoTie z hz
  have he := refreshWorldOffers_update_candidate_value i t ω.2 ω.1 z
  have hx := congrArg Prod.fst he
  have hu := congrArg (fun w : World n Unit => w.2.1) he
  rw [hx,hu] at h
  simp only [Policy.candidateValueSelectionIndicator,refreshCandidateValuePair,h]

lemma Policy.candidateDisagreementWeight_refresh (π : Policy Unit n) (i : Fin n)
    (y : ℝ → ℝ) {t : ℝ} (ht : t<1) (ω : World n Unit×ℝ)
    (hNoTie : ∀ j,j≠i → ω.1.2.1 j≠t) (z : Fin n → ℝ×ℝ) (hz : ∀ j,0<(z j).2) :
    π.candidateDisagreementWeight i y t (refreshCandidateValuePair i t (ω,z))=
      π.candidateDisagreementWeight i y t ω := by
  have h₁ := π.candidateSelectionIndicator_refresh i ht ω.1 hNoTie z hz
  have h₂ := π.candidateValueSelectionIndicator_refresh i ht ω hNoTie z hz
  have hValue : (refreshWorldOffers i t (ω.1,z)).1 i=ω.1.1 i := by
    simp only [refreshWorldOffers,offerPairsWorld,refreshOfferFamily,worldOfferPairs,ite_true]
  dsimp only [Policy.candidateDisagreementWeight]
  rw [h₂]
  change |y ((refreshWorldOffers i t (ω.1,z)).1 i)-y ω.2| *
    |π.candidateSelectionIndicator i t (refreshWorldOffers i t (ω.1,z))-
      π.candidateValueSelectionIndicator i t ω|=_
  rw [hValue,h₁]

/-- Prefix-weight invariance is derived under the actual independent laws. -/
theorem Policy.candidateDisagreementWeight_refresh_ae (π : Policy Unit n)
    (P : Instance n) (i : Fin n) (y : ℝ → ℝ) {t : ℝ} (ht : t<1) :
    ∀ᵐ z ∂((P.worldLaw (Measure.dirac ())).prod (P.law i)).prod P.offerPairsLaw,
      π.candidateDisagreementWeight i y t (refreshCandidateValuePair i t z)=
        π.candidateDisagreementWeight i y t z.1 := by
  have hNoTie : ∀ᵐ ω : World n Unit ∂P.worldLaw (Measure.dirac ()),∀ j,ω.2.1 j≠t :=
    ae_all_iff.mpr fun j => (P.world_clock_measurePreserving (Measure.dirac ()) j).quasiMeasurePreserving.ae
      (Instance.uniformClock.ae_ne t)
  have hOld : MeasurePreserving (fun z : (World n Unit×ℝ)×(Fin n → ℝ×ℝ) => z.1.1)
      (((P.worldLaw (Measure.dirac ())).prod (P.law i)).prod P.offerPairsLaw)
      (P.worldLaw (Measure.dirac ())) := measurePreserving_fst.comp measurePreserving_fst
  filter_upwards [hOld.quasiMeasurePreserving.ae hNoTie,
    (measurePreserving_snd (μ:=(P.worldLaw (Measure.dirac ())).prod (P.law i))
      (ν:=P.offerPairsLaw)).quasiMeasurePreserving.ae P.offerPairs_clocks_positive] with z htie hz
  exact π.candidateDisagreementWeight_refresh i y ht z.1 (fun j _ => htie j) z.2 hz

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Policy.candidateDurationDifference (π : Policy Unit n) (i : Fin n) (t : ℝ)
    (z : World n Unit×ℝ) : ℝ :=
  |π.stoppingTime () Finset.univ z.1.1 (Function.update z.1.2.1 i t)-
    π.stoppingTime () Finset.univ (Function.update z.1.1 i z.2) (Function.update z.1.2.1 i t)|

lemma Policy.candidateSelectionIndicator_measurable (π : Policy Unit n) (hπ : π.IsMeasurable)
    (i : Fin n) (t : ℝ) : Measurable (π.candidateSelectionIndicator i t) :=
  Measurable.ite (π.measurableSet_actualSelects hπ measurable_const (fun j => by fun_prop)
    (fun j => by fun_prop) Finset.univ i) measurable_const measurable_const

lemma Policy.candidateValueSelectionIndicator_measurable (π : Policy Unit n) (hπ : π.IsMeasurable)
    (i : Fin n) (t : ℝ) : Measurable (π.candidateValueSelectionIndicator i t) :=
  Measurable.ite (π.measurableSet_actualSelects hπ measurable_const (fun j => by fun_prop)
    (fun j => by fun_prop) Finset.univ i) measurable_const measurable_const

lemma Policy.candidateDisagreementWeight_measurable (π : Policy Unit n) (hπ : π.IsMeasurable)
    (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y) (t : ℝ) :
    Measurable (π.candidateDisagreementWeight i y t) := by
  have hY : Measurable (fun z : World n Unit×ℝ => y (z.1.1 i)-y z.2) :=
    (hy.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).sub
      (hy.comp measurable_snd)
  have hI := ((π.candidateSelectionIndicator_measurable hπ i t).comp measurable_fst).sub
    (π.candidateValueSelectionIndicator_measurable hπ i t)
  change Measurable (fun z : World n Unit×ℝ => |y (z.1.1 i)-y z.2| *
    |π.candidateSelectionIndicator i t z.1-π.candidateValueSelectionIndicator i t z|)
  simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.mul_def,Function.comp_def] using hY.norm.mul hI.norm

lemma Policy.candidateDurationDifference_measurable (π : Policy Unit n) (hπ : π.IsMeasurable)
    (i : Fin n) (t : ℝ) : Measurable (π.candidateDurationDifference i t) := by
  have h₁ : Measurable (fun z : World n Unit×ℝ => π.stoppingTime () Finset.univ z.1.1 (Function.update z.1.2.1 i t)) :=
    π.measurable_stoppingTime hπ measurable_const (fun j => by fun_prop) (fun j => by fun_prop) Finset.univ
  have h₂ : Measurable (fun z : World n Unit×ℝ => π.stoppingTime () Finset.univ
      (Function.update z.1.1 i z.2) (Function.update z.1.2.1 i t)) :=
    π.measurable_stoppingTime hπ measurable_const (fun j => by fun_prop) (fun j => by fun_prop) Finset.univ
  change Measurable (fun z : World n Unit×ℝ =>
    |π.stoppingTime () Finset.univ z.1.1 (Function.update z.1.2.1 i t)-
      π.stoppingTime () Finset.univ (Function.update z.1.1 i z.2) (Function.update z.1.2.1 i t)|)
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using (h₁.sub h₂).norm

lemma Policy.candidateSelectionVariation_bound (π : Policy Unit n) (i : Fin n) (t : ℝ)
    (z : World n Unit×ℝ) :
    |π.candidateSelectionIndicator i t z.1-π.candidateValueSelectionIndicator i t z|≤1 := by
  dsimp only [Policy.candidateSelectionIndicator,Policy.candidateValueSelectionIndicator]
  split_ifs <;> norm_num

lemma candidateScoreVariation_bound (y : ℝ → ℝ) (hy : ∀ a,y a∈Icc (0:ℝ) 1)
    (a b : ℝ) : |y a-y b|≤1 :=
  abs_le.mpr ⟨by linarith only [(hy a).1,(hy b).2],by linarith only [(hy a).2,(hy b).1]⟩

lemma Policy.candidateDisagreementWeight_bounds (π : Policy Unit n) (i : Fin n)
    (y : ℝ → ℝ) (hy : ∀ a,y a∈Icc (0:ℝ) 1) (t : ℝ) (z : World n Unit×ℝ) :
    π.candidateDisagreementWeight i y t z∈Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  exact mul_le_one₀ (candidateScoreVariation_bound y hy _ _) (abs_nonneg _)
    (π.candidateSelectionVariation_bound i t z)

lemma Policy.candidateDurationDifference_bounds_ae (π : Policy Unit n) (P : Instance n)
    (i : Fin n) {t : ℝ} (ht0 : 0≤t) :
    ∀ᵐ z : World n Unit×ℝ ∂(P.worldLaw (Measure.dirac ())).prod (P.law i),
      π.candidateDurationDifference i t z∈Icc (0:ℝ) 1 := by
  filter_upwards [(measurePreserving_fst (μ:=P.worldLaw (Measure.dirac ()))
    (ν:=P.law i)).quasiMeasurePreserving.ae (P.world_clocks_mem_unitInterval (Measure.dirac ()))] with z hz
  have hnon : ∀ j,0≤(Function.update z.1.2.1 i t) j := by
    intro j
    by_cases hji : j=i
    · simpa only [hji,Function.update_self] using ht0
    · simpa only [Function.update_of_ne hji] using (hz j).1
  refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [π.stoppingTime_nonneg () Finset.univ z.1.1 _ hnon,
      π.stoppingTime_le_one () Finset.univ (Function.update z.1.1 i z.2) (Function.update z.1.2.1 i t)]
  · linarith only [π.stoppingTime_nonneg () Finset.univ (Function.update z.1.1 i z.2) _ hnon,
      π.stoppingTime_le_one () Finset.univ z.1.1 (Function.update z.1.2.1 i t)]

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Policy.refreshedCandidateDuration (π : Policy Unit n) (i : Fin n) (t : ℝ)
    (ω : World n Unit) (a : ℝ) (ξ : Fin n → ℝ×ℝ) : ℝ :=
  π.stoppingTime () Finset.univ (refreshWorldOffers i t ((Function.update ω.1 i a,ω.2),ξ)).1
    (Function.update (refreshWorldOffers i t ((Function.update ω.1 i a,ω.2),ξ)).2.1 i t)

lemma Policy.refreshedCandidateDuration_forceClock (π : Policy Unit n) (i : Fin n) (t : ℝ)
    (ω : World n Unit) (a : ℝ) (ξ : Fin n → ℝ×ℝ) :
    π.refreshedCandidateDuration i t (Instance.replaceClock i (ω,t)) a ξ=
      π.refreshedCandidateDuration i t ω a ξ := by
  have he := refreshWorldOffers_update_candidate_clock i t t
    (Function.update ω.1 i a,ω.2) ξ
  have hx := congrArg Prod.fst he
  have hu := congrArg (fun w : World n Unit => w.2.1) he
  dsimp only [Policy.refreshedCandidateDuration,Instance.replaceClock]
  rw [hx,hu,Function.update_idem]

lemma Policy.candidateDurationDifference_refresh_eq (π : Policy Unit n) (i : Fin n) (t : ℝ)
    (z : World n Unit×ℝ) (ξ : Fin n → ℝ×ℝ) :
    π.candidateDurationDifference i t (refreshCandidateValuePair i t (z,ξ))=
      |π.refreshedCandidateDuration i t z.1 (z.1.1 i) ξ-
        π.refreshedCandidateDuration i t z.1 z.2 ξ| := by
  have he := refreshWorldOffers_update_candidate_value i t z.2 z.1 ξ
  have hx := congrArg Prod.fst he
  have hu := congrArg (fun w : World n Unit => w.2.1) he
  dsimp only [Policy.refreshedCandidateDuration,Policy.candidateDurationDifference,refreshCandidateValuePair]
  rw [Function.update_eq_self,hx,hu]

end ProphetSecretary.Model
