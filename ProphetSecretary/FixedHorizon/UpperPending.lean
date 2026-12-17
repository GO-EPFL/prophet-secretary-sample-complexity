import ProphetSecretary.FixedHorizon.UpperReach
import ProphetSecretary.Reach.Pending
import ProphetSecretary.Reach.IndependentReachBounds

/-!
# The count gain on the manuscript's probability space

The two forced branches are measurable online policies. Their seed may carry
training information. Both pending stopping times are computed by the model's
ordinary coordinate suppression. Independence of the pending duration difference
and the candidate clock is then a theorem, even if the policy uses its entire
observed history. Integrals of the branch averages integrate out the fresh coin.
-/

open MeasureTheory Set ProbabilityTheory
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

def early (s t : ℝ) : ℝ := if t ≤ s then 1 else 0

def centeredCount (s : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ j, (1 - early s (u j)) - (n : ℝ) * (1 - s)

def stop (π : Policy Seed n) (ω : World n Seed) : ℝ :=
  π.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1

def pending (π : Policy Seed n) (i : Fin n) (ω : World n Seed) : ℝ :=
  π.pendingTime ω.2.2 ω.1 ω.2.1 i

lemma early_measurable (s : ℝ) : Measurable (early s) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma early_mem (s t : ℝ) : early s t ∈ Icc (0 : ℝ) 1 := by
  unfold early
  split_ifs <;> simp

lemma centeredCount_measurable (s : ℝ) : Measurable (centeredCount (n := n) s) := by
  unfold centeredCount
  exact (Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.sub ((early_measurable s).comp (measurable_pi_apply j))).sub
      measurable_const

lemma plusProbability_measurable (width : ℝ) : Measurable (plusProbability width) := by
  unfold plusProbability
  fun_prop

lemma early_integral {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t, early s t ∂Instance.uniformClock) = s := by
  unfold Instance.uniformClock
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact Reach.integral_reach_clock hs.1 hs.2

lemma pending_gap_centered (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (i : Fin n) (hi lo : Policy Seed n) (hhi : hi.IsMeasurable) (hlo : lo.IsMeasurable)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ ω : World n Seed, (early s (ω.2.1 i) - s) *
      (pending hi i ω - pending lo i ω) ∂P.worldLaw ν) = 0 := by
  let μ := P.worldLaw ν
  let gap : World n Seed → ℝ := fun ω => pending hi i ω - pending lo i ω
  let U : World n Seed → ℝ := fun ω => ω.2.1 i
  let f : ℝ → ℝ := fun t => early s t - s
  have hm : Measurable gap :=
    (hi.measurable_pendingWorldTime hhi i).sub (lo.measurable_pendingWorldTime hlo i)
  have hU : Measurable U := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hf : Measurable f := (early_measurable s).sub measurable_const
  have hind : IndepFun gap U μ := by
    have h := P.erasedFunctional_candidate_independent ν i gap hm (by
      intro ω
      dsimp [gap, pending, Instance.eraseWorld, eraseCoordinate]
      rw [hi.pendingTime_update, lo.pendingTime_update])
    exact h.comp measurable_id measurable_snd
  have hI : Integrable (early s) Instance.uniformClock :=
    Reach.integrable_of_ae_unit _ (early_measurable s).aestronglyMeasurable
      (Filter.Eventually.of_forall (early_mem s))
  have hfzero : (∫ t, f t ∂Instance.uniformClock) = 0 := by
    dsimp [f]
    rw [integral_sub hI (integrable_const _), early_integral hs, integral_const]
    simp
  have hprod := hind.symm.map_prod_eq_prod_map_map hU.aemeasurable hm.aemeasurable
  have hmap : μ.map U = Instance.uniformClock := P.world_clock_map ν i
  let F : ℝ × ℝ → ℝ := fun z => f z.1 * z.2
  have hF : Measurable F := (hf.comp measurable_fst).mul measurable_snd
  change (∫ ω, F (U ω, gap ω) ∂μ) = 0
  rw [← integral_map (hU.prodMk hm).aemeasurable hF.aestronglyMeasurable, hprod, hmap]
  haveI : IsProbabilityMeasure (μ.map gap) := Measure.isProbabilityMeasure_map hm.aemeasurable
  exact (integral_prod_mul (μ := Instance.uniformClock) (ν := μ.map gap) f id).trans
    (by rw [hfzero, zero_mul])

lemma branch_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u v x : Ω → ℝ} (width : ℝ)
    (hx : Measurable x) (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun ω => branchAverage (plusProbability width (x ω)) (u ω) (v ω)) μ := by
  have hm : Measurable (fun ω => plusProbability width (x ω)) :=
    (plusProbability_measurable width).comp hx
  have hhi : Integrable (fun ω => plusProbability width (x ω) * u ω) μ := by
    apply hu.bdd_mul (c := 1) hm.aestronglyMeasurable
    filter_upwards [] with ω
    have h := plusProbability_mem width (x ω)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hlo : Integrable (fun ω => (1 - plusProbability width (x ω)) * v ω) μ := by
    have hmeas : Measurable (fun ω => 1 - plusProbability width (x ω)) :=
      measurable_const.sub hm
    apply hv.bdd_mul (c := 1) hmeas.aestronglyMeasurable
    filter_upwards [] with ω
    have h := plusProbability_mem width (x ω)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  exact hhi.add hlo

/-- Count gain for two finite, measurable policies under the manuscript's
product values, independent uniform clocks, and independent seed. -/
theorem count_reach_world (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (i : Fin n) (hi lo : Policy Seed n) (hhi : hi.IsMeasurable) (hlo : lo.IsMeasurable)
    {s width : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : 8 ≤ width)
    (hord : ∀ᵐ ω ∂P.worldLaw ν, stop lo ω ≤ stop hi ω)
    (hhiDom : ∀ᵐ ω ∂P.worldLaw ν, stop hi ω ≤ pending hi i ω)
    (hloDom : ∀ᵐ ω ∂P.worldLaw ν, stop lo ω ≤ pending lo i ω) :
    s * (∫ ω, stop hi ω - stop lo ω ∂P.worldLaw ν) -
      (∫ ω : World n Seed, (if |centeredCount s ω.2.1| ≤ width / 8 then (0 : ℝ) else 1) *
        (stop hi ω - stop lo ω) ∂P.worldLaw ν) ≤
    width * ((∫ ω : World n Seed, branchAverage
      (plusProbability width (centeredCount s ω.2.1 + early s (ω.2.1 i)))
      (pending hi i ω) (pending lo i ω) ∂P.worldLaw ν) -
      (∫ ω : World n Seed, branchAverage (plusProbability width (centeredCount s ω.2.1))
        (stop hi ω) (stop lo ω) ∂P.worldLaw ν)) := by
  let x : World n Seed → ℝ := fun ω => centeredCount s ω.2.1
  let e : World n Seed → ℝ := fun ω => early s (ω.2.1 i)
  have hx : Measurable x := (centeredCount_measurable s).comp
    (measurable_fst.comp measurable_snd)
  have he : Measurable e := (early_measurable s).comp
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hu : Integrable (stop hi) (P.worldLaw ν) := P.integrable_worldTime ν hi hhi Finset.univ
  have hv : Integrable (stop lo) (P.worldLaw ν) := P.integrable_worldTime ν lo hlo Finset.univ
  have ha : Integrable (pending hi i) (P.worldLaw ν) := P.integrable_pendingTime ν hi hhi i
  have hb : Integrable (pending lo i) (P.worldLaw ν) := P.integrable_pendingTime ν lo hlo i
  have he01 : ∀ᵐ ω ∂P.worldLaw ν, e ω ∈ Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω => early_mem _ _
  refine count_reach_integral (x := x) (e := e) hw hs he01 hord hhiDom hloDom
    (branch_integrable width hx hu hv) (branch_integrable width (hx.add he) ha hb)
    (hu.sub hv) ?_ (pending_gap_centered P ν i hi lo hhi hlo hs) ?_
  · have hme : Measurable (fun ω => e ω - s) := he.sub measurable_const
    apply (ha.sub hb).bdd_mul (c := 1) hme.aestronglyMeasurable
    filter_upwards [he01] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hω.1, hs.2], by linarith [hω.2, hs.1]⟩
  · have ht : Measurable (fun ω => if |x ω| ≤ width / 8 then (0 : ℝ) else 1) :=
      Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hx) measurable_const)
        measurable_const measurable_const
    apply (hu.sub hv).bdd_mul (c := 1) ht.aestronglyMeasurable
    filter_upwards [] with ω
    split_ifs <;> norm_num

end

end ProphetSecretary.FixedHorizon
