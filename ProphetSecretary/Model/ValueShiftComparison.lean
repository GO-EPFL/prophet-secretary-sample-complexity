import ProphetSecretary.Model.PositiveSelection
import ProphetSecretary.Reach.Robust
import Mathlib.Probability.HasLaw

/-!
# Positive-part shifts and selected correction

A policy observes the shifted values while its pullback retains the
original observations. Every selected positive displayed value recovers
exactly its signed shift. The prophet correction uses its original
winning identity, with zero correction at a zero maximum.
-/

open MeasureTheory Set Filter
open scoped Classical BigOperators

namespace ProphetSecretary.Model

variable {n : ℕ}

def valueShift (d : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ) : ℝ := max 0 (x-d i x)

lemma measurable_valueShift (d : Fin n → ℝ → ℝ) (hd : ∀ i, Measurable (d i)) (i : Fin n) :
    Measurable (valueShift d i) := measurable_const.max (measurable_id.sub (hd i))

lemma valueShift_displacement (d : Fin n → ℝ → ℝ) {B x : ℝ} (hB : 0≤B)
    (hd : ∀ i a, |d i a|≤B) (i : Fin n) (hx : 0≤x) : |valueShift d i x-x|≤B := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hd i x)
  apply abs_le.mpr
  constructor
  · have := le_max_right 0 (x-d i x)
    change -B≤max 0 (x-d i x)-x
    linarith
  · apply sub_le_iff_le_add.mpr
    exact max_le (by linarith) (by linarith)

lemma valueShift_add_correction {d : Fin n → ℝ → ℝ} {i : Fin n} {x : ℝ}
    (h : 0<valueShift d i x) : valueShift d i x+d i x=x := by
  have hx : 0<x-d i x := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [valueShift,max_eq_right hx.le]
  ring

noncomputable def Instance.shifted (P : Instance n) (d : Fin n → ℝ → ℝ)
    (hd : ∀ i, Measurable (d i)) : Instance n :=
  P.mapValues (valueShift d) (measurable_valueShift d hd)
    (fun _ => Eventually.of_forall (fun _ => le_max_left _ _))

lemma Instance.shifted_bounded (P : Instance n) {H B : ℝ} (hH : 0≤H) (hB : 0≤B)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x≤H) (d : Fin n → ℝ → ℝ)
    (hd : ∀ i, Measurable (d i)) (hb : ∀ i x, |d i x|≤B) :
    ∀ i, ∀ᵐ y ∂(P.shifted d hd).law i, y≤H+B := by
  intro i
  apply (ae_map_iff (measurable_valueShift d hd i).aemeasurable measurableSet_Iic).mpr
  filter_upwards [hcap i] with x hx
  change max 0 (x-d i x)≤H+B
  exact max_le (add_nonneg hH hB) (by linarith [(abs_le.mp (hb i x)).1])

lemma maximum_valueShift_lower (d : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    Instance.maximum x-prophetResponse d x≤Instance.maximum (fun i => valueShift d i (x i)) := by
  by_cases hx : 0<Instance.maximum x
  · obtain ⟨i,hi⟩ := exists_prophetWins hx
    rw [prophetResponse_eq_of_winner d hi,← hi.2.1]
    exact (le_max_right (0 : ℝ) (x i-d i (x i))).trans (Instance.le_maximum (fun j => valueShift d j (x j)) i)
  · have he : Instance.maximum x=0 := le_antisymm (not_lt.mp hx) (Instance.maximum_nonnegative x)
    rw [prophetResponse_zero_of_maximum_zero d he,he,sub_zero]
    exact Instance.maximum_nonnegative _

lemma Policy.pullback_shift_reward (π : Policy Unit n) (d : Fin n → ℝ → ℝ)
    (x u : Fin n → ℝ)
    (hpos : ∀ i, π.ActualSelects () Finset.univ (fun j => valueShift d j (x j)) u i →
      0<valueShift d i (x i)) :
    (π.pullbackValuesBy id (fun _ => valueShift d)).reward () Finset.univ x u =
      π.reward () Finset.univ (fun j => valueShift d j (x j)) u+
      (π.pullbackValuesBy id (fun _ => valueShift d)).mappedReward d () Finset.univ x u := by
  unfold Policy.reward Policy.mappedReward
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := π.pullbackValuesBy_actualSelects_iff id (fun _ => valueShift d) () Finset.univ x u i
  dsimp only [id_eq] at he
  by_cases hi : π.ActualSelects () Finset.univ (fun j => valueShift d j (x j)) u i
  · rw [if_pos hi,if_pos (he.mpr hi)]
    simp only [if_pos (he.mpr hi)]
    exact (valueShift_add_correction (hpos i hi)).symm
  · simp only [if_neg hi,if_neg (mt he.mp hi),zero_add]

lemma RandomizedPolicy.integrable_boundedSelectedResponse (π : RandomizedPolicy n) (P : Instance n)
    (d : Fin n → ℝ → ℝ) (hd : ∀ i, Measurable (d i)) {B : ℝ} (hB : 0≤B)
    (hb : ∀ i x, |d i x|≤B) :
    Integrable (fun ω : π.World => π.rule.mappedReward d ω.2.2 Finset.univ ω.1 ω.2.1)
      (P.worldLaw π.seedLaw) :=
  π.rule.integrable_selectedTag π.measurable_rule (P.worldLaw π.seedLaw)
    (measurable_snd.comp measurable_snd) (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    (fun i => (hd i).comp ((measurable_pi_apply i).comp measurable_fst)) hB
    (Eventually.of_forall fun ω i => hb i (ω.1 i))

lemma Instance.integrable_boundedProphetResponse (P : Instance n) (d : Fin n → ℝ → ℝ)
    (hd : ∀ i, Measurable (d i)) {B : ℝ} (hB : 0≤B) (hb : ∀ i x, |d i x|≤B) :
    Integrable (prophetResponse d) P.valuesLaw := by
  apply Integrable.of_bound (measurable_prophetResponse d hd).aestronglyMeasurable B
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using prophetResponse_abs_le d hB hb x

lemma Instance.expectedMaximum_shifted_lower (P : Instance n) {H B : ℝ} (hH : 0≤H) (hB : 0≤B)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x≤H) (d : Fin n → ℝ → ℝ)
    (hd : ∀ i, Measurable (d i)) (hb : ∀ i x, |d i x|≤B) :
    P.expectedMaximum-P.expectedProphetResponse d≤(P.shifted d hd).expectedMaximum := by
  let Q := P.shifted d hd
  have hP := P.integrable_maximum_of_bounded hcap
  have hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hB hcap d hd hb)
  have hm := P.mapValues_measurePreserving (valueShift d) (measurable_valueShift d hd)
    (fun _ => Eventually.of_forall (fun _ => le_max_left _ _))
  have hI := P.integrable_boundedProphetResponse d hd hB hb
  have hF := hm.integrable_comp_of_integrable hQ
  have h := integral_mono (hP.sub hI) hF (maximum_valueShift_lower d)
  change (∫ x, Instance.maximum x-prophetResponse d x ∂P.valuesLaw)≤_ at h
  rw [integral_sub hP hI] at h
  change P.expectedMaximum-P.expectedProphetResponse d≤_ at h
  exact h.trans_eq (hm.hasLaw.integral_comp Instance.measurable_maximum.aestronglyMeasurable)

/-- The expected recovered shift for the optimum of the displayed instance.
The selected correction vanishes when no offer is selected. -/
theorem Instance.shiftedPolicy_reward_identity (P : Instance n) {H B : ℝ} (hH : 0≤H) (hB : 0≤B)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x≤H) (d : Fin n → ℝ → ℝ)
    (hd : ∀ i, Measurable (d i)) (hb : ∀ i x, |d i x|≤B) {w c : ℝ} (hw : 0<w) (hc : 0<c) :
    let Q := P.shifted d hd
    let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hB hcap d hd hb)
    let π := Q.valuePolicy hQ hw.le hc.le
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    σ.expectedReward P=π.expectedReward Q+σ.selectedResponse P d := by
  dsimp only
  let Q := P.shifted d hd
  let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hB hcap d hd hb)
  let π := Q.valuePolicy hQ hw.le hc.le
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  have hm := P.transformWorld_measurePreserving (valueShift d) (measurable_valueShift d hd)
    (fun _ => Eventually.of_forall (fun _ => le_max_left _ _)) π.seedLaw
  have hi := hm.integrable_comp_of_integrable (π.integrable_realizedReward Q hQ)
  have ht := σ.integrable_boundedSelectedResponse P d hd hB hb
  have hp := hm.quasiMeasurePreserving.ae (Q.canonical_selected_value_positive_ae hQ hw hc)
  have he : σ.expectedReward P=∫ ω : σ.World,
      π.realizedReward (transformWorld (valueShift d) ω)+σ.rule.mappedReward d ω.2.2 Finset.univ ω.1 ω.2.1
        ∂P.worldLaw σ.seedLaw := by
    apply integral_congr_ae
    filter_upwards [hp] with ω hω
    rcases ω with ⟨x,u,r⟩
    cases r
    exact π.rule.pullback_shift_reward d x u hω
  change σ.expectedReward P=π.expectedReward Q+σ.selectedResponse P d
  rw [he]
  have hi' : Integrable (fun ω : σ.World => π.realizedReward (transformWorld (valueShift d) ω)) (P.worldLaw σ.seedLaw) := hi
  rw [integral_add hi' ht]
  congr 1
  exact hm.hasLaw.integral_comp π.measurable_realizedReward.aestronglyMeasurable

/-- Paper equation `eq:shift-comparison`, for bounded signed measurable shifts. -/
theorem Instance.valueShift_comparison (P : Instance n) {H B : ℝ} (hH : 0≤H) (hB : 0≤B)
    (hcap : ∀ i, ∀ᵐ x ∂P.law i, x≤H) (d : Fin n → ℝ → ℝ)
    (hd : ∀ i, Measurable (d i)) (hb : ∀ i x, |d i x|≤B) {w c : ℝ}
    (hw : 0<w) (hc : 0<c) (hSum : w+c=1) :
    let Q := P.shifted d hd
    let hQ := Q.integrable_maximum_of_bounded (P.shifted_bounded hH hB hcap d hd hb)
    let π := Q.valuePolicy hQ hw.le hc.le
    let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
    w*σ.selectedResponse P d≤normalizedScalarGap P w+optimalCompetitiveRatio*w*P.expectedProphetResponse d := by
  let Q := P.shifted d hd
  have hCap := P.shifted_bounded hH hB hcap d hd hb
  let hQ := Q.integrable_maximum_of_bounded hCap
  let π := Q.valuePolicy hQ hw.le hc.le
  let σ := π.pullbackValuesIndexed (valueShift d) (measurable_valueShift d hd)
  have hP := P.integrable_maximum_of_bounded hcap
  have hR := P.shiftedPolicy_reward_identity hH hB hcap d hd hb hw hc
  have hT := π.expectedDuration_mapValues P (valueShift d) (measurable_valueShift d hd)
    (fun _ => Eventually.of_forall (fun _ => le_max_left _ _))
  have hOpt := Q.valuePolicy_optimal hQ hw hc.le
  have hLift := scalarObjective_le_optimal σ P hP hw.le hc.le
  have hRob := globalScalar_inequality Q (add_nonneg hH hB) hCap hw.le hc.le
  have hMax := P.expectedMaximum_shifted_lower hH hB hcap d hd hb
  have hScale := mul_le_mul_of_nonneg_left hMax (mul_nonneg optimalCompetitiveRatio_nonnegative hw.le)
  change σ.expectedReward P=π.expectedReward Q+σ.selectedResponse P d at hR
  change π.expectedDuration Q=σ.expectedDuration P at hT
  change π.scalarObjective Q w c=optimalScalarValue Q w c at hOpt
  rw [σ.scalarObjective_eq P hP] at hLift
  rw [π.scalarObjective_eq Q hQ] at hOpt
  change w*σ.selectedResponse P d≤normalizedScalarGap P w+_
  unfold normalizedScalarGap scalarGap
  rw [show 1-w=c by linarith only [hSum]]
  change optimalCompetitiveRatio*w*(P.expectedMaximum-P.expectedProphetResponse d)≤optimalCompetitiveRatio*w*Q.expectedMaximum at hScale
  rw [hR,← hT] at hLift
  nlinarith only [hOpt,hLift,hRob,hScale]

end ProphetSecretary.Model
