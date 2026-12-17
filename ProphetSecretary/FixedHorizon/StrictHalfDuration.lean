import ProphetSecretary.Model.HalfGuarantee
import ProphetSecretary.Model.SingleIdentityAfter
import ProphetSecretary.Reach.FiniteStrictReach

/-! # Uniform reach for a sparse fixed threshold -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.StrictHalf
open Model

variable {n : ℕ}

lemma clock_mean : (∫ u : ℝ, 1-u ∂Instance.uniformClock) = 1/2 := by
  have h := Instance.uniformClock_after_duration (t := 0) le_rfl zero_le_one
  have hI : Integrable (fun u : ℝ => u) Instance.uniformClock := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu
    exact le_trans (Real.norm_eq_abs u).le ((abs_of_nonneg hu.1).le.trans hu.2)
  have hmean : (∫ u : ℝ, u ∂Instance.uniformClock) = 1/2 := by
    have he : (fun u : ℝ => u) =ᵐ[Instance.uniformClock] (fun u => if 0 ≤ u then u else 1) := by
      filter_upwards [show ∀ᵐ u ∂Instance.uniformClock, u ∈ Icc (0 : ℝ) 1 from
        ae_restrict_mem measurableSet_Icc] with u hu
      exact (if_pos hu.1).symm
    rw [integral_congr_ae he, h]
    ring
  rw [integral_sub (integrable_const (1:ℝ)) hI, hmean, integral_const, probReal_univ, one_smul]
  ring

noncomputable def spent (t : ℝ) (i : Fin n) (ω : World n Unit) : ℝ :=
  (Ici t).indicator (fun _ => (1:ℝ)) (ω.1 i) * (1-ω.2.1 i)

lemma spent_expectation (P : Instance n) (t : ℝ) (i : Fin n) :
    Integrable (spent t i) (P.worldLaw (Measure.dirac ())) ∧
    (∫ ω, spent t i ω ∂P.worldLaw (Measure.dirac ())) = (P.law i).real (Ici t) * (1/2) := by
  let f := (Ici t).indicator (fun _ => (1:ℝ))
  let g := fun u : ℝ => 1-u
  let F := fun p : ℝ × ℝ => f p.1 * g p.2
  have hm : Measurable F := ((measurable_const.indicator measurableSet_Ici).comp measurable_fst).mul
    (measurable_const.sub measurable_snd)
  have hp := P.world_candidate_measurePreserving (Measure.dirac ()) i
  have hI : Integrable F ((P.law i).prod Instance.uniformClock) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    have hu : ∀ᵐ u ∂Instance.uniformClock, u ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hu] with p h
    change p.2 ∈ Icc (0:ℝ) 1 at h
    by_cases hx : p.1 ∈ Ici t
    · simp only [F, f, g, Set.indicator_of_mem hx, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h.2)]
      exact sub_le_self _ h.1
    · simp [F, f, hx]
  refine ⟨hp.integrable_comp_of_integrable hI, ?_⟩
  have he := integral_map (μ := P.worldLaw (Measure.dirac ())) hp.measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  apply he.symm.trans
  rw [show F = (fun p => f p.1 * g p.2) from rfl, integral_prod_mul]
  have hf := integral_indicator_const (μ := P.law i) (1:ℝ) (measurableSet_Ici (a := t))
  rw [smul_eq_mul, mul_one] at hf
  exact congrArg₂ (· * ·) hf clock_mean

lemma time_bound (t : ℝ) (ω : World n Unit) (hu : ∀ i, ω.2.1 i ≤ 1) :
    1 - ∑ i, spent t i ω ≤ (constantThresholdRule t n).stoppingTime () Finset.univ ω.1 ω.2.1 := by
  have hnn (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ spent t i ω :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sub_nonneg.mpr (hu i))
  apply ((constantThresholdRule t n).le_stoppingTime_iff _ _ _ _ _).mpr
  refine ⟨sub_le_self _ (Finset.sum_nonneg hnn), ?_⟩
  intro i hi
  have hx : ω.1 i ∈ Ici t := (constantThresholdRule_action t _ _ _ i).mp
    (((constantThresholdRule t n).mem_accepted _ _ _ _ i).mp hi).2
  have h := Finset.single_le_sum hnn (Finset.mem_univ i)
  rw [spent, Set.indicator_of_mem hx, one_mul] at h
  linarith

theorem sparse_reach (P : Instance n) (t : ℝ)
    (htail : (∑ i, (P.law i).real (Ici t)) ≤ 9/10) (i : Fin n) :
    11/20 ≤ (constantThresholdRule t n).reachProbability P (Measure.dirac ()) i := by
  have hmono : MonotoneThresholds (fun (_ : Unit) (_ : Finset (Fin n)) (_ : ℝ) (_ : Fin n) => t) :=
    fun _ _ _ _ _ _ _ => le_rfl
  apply le_trans _ (thresholdPolicy.meanDuration_le_reachProbability _ hmono
    (constantThresholdRule_isMeasurable t n) P (Measure.dirac ()) i)
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin n))
    (fun j _ => (spent_expectation P t j).1)
  have htime := P.integrable_worldTime (Measure.dirac ()) (constantThresholdRule t n)
    (constantThresholdRule_isMeasurable t n) Finset.univ
  have h := integral_mono_ae ((integrable_const (1:ℝ)).sub hsum) htime (by
    filter_upwards [P.world_clocks_mem_unitInterval (Measure.dirac ())] with ω hu
    rcases ω with ⟨x,u,⟨⟩⟩
    exact time_bound t (x,u,()) (fun k => (hu k).2))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const (1:ℝ)) hsum, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun j _ => (spent_expectation P t j).1)] at h
  apply le_trans _ h
  simp_rw [(fun j => (spent_expectation P t j).2)]
  rw [← Finset.sum_mul]
  linarith only [htail]

end ProphetSecretary.FixedHorizon.StrictHalf
