import ProphetSecretary.FixedHorizon.HybridTraining

/-! # Conditional means of the mixed empirical policy -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

noncomputable section

variable {n k : ℕ} [NeZero k] {Seed : Type} [MeasurableSpace Seed]

def mixedAt (Z : Reservoir n k × Seed → ℝ) (d s width mix : ℝ)
    (p : Reservoir n k × Seed) : Policy ((Unit × ℝ) × ℝ) n :=
  mixedRule (totalEmpiricalInstance p.1) (Z p) d s width mix

def mixedTrainingRule (Z : Reservoir n k × Seed → ℝ) (d s width mix : ℝ) :
    Policy (((Reservoir n k × Seed) × ℝ) × ℝ) n :=
  ((selectedForced Z 0 0).comapSeed Prod.fst).uniformMix (selectedHybrid Z d s width) mix

lemma mixedTrainingRule_measurable {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) {d : ℝ} (hd : 0 ≤ d) (hz : ∀ p, d ≤ Z p) (s width mix : ℝ) :
    (mixedTrainingRule Z d s width mix).IsMeasurable :=
  Policy.uniformMix_isMeasurable _ _
    (Policy.comapSeed_isMeasurable measurable_fst _ (selectedForced_measurable hZ 0 0
      (fun p => hd.trans (hz p)) (fun p => by simpa using hd.trans (hz p))))
    (selectedHybrid_measurable hZ hd hz s width) mix

omit [MeasurableSpace Seed] in
lemma mixedTrainingRule_decide (Z : Reservoir n k × Seed → ℝ) (d s width mix : ℝ)
    (p : Reservoir n k × Seed) (r : (Unit × ℝ) × ℝ) (t : ℝ) (j : Fin n) (x : ℝ) (H : History n) :
    (mixedTrainingRule Z d s width mix).decide ((p,r.1.2),r.2) t j x H =
      (mixedAt Z d s width mix p).decide r t j x H := by
  simp only [mixedTrainingRule,mixedAt,mixedRule,Policy.uniformMix,Policy.comapSeed,
    selectedHybrid_decide,selectedForced,add_zero,clippedRule]

omit [MeasurableSpace Seed] in
lemma mixedTrainingRule_outcomes (Z : Reservoir n k × Seed → ℝ) (d s width mix : ℝ)
    (p : Reservoir n k × Seed) (ω : World n ((Unit × ℝ) × ℝ)) :
    let A := mixedTrainingRule Z d s width mix
    let R := mixedAt Z d s width mix p
    let r := ((p,ω.2.2.1.2),ω.2.2.2)
    A.reward r Finset.univ ω.1 ω.2.1 = R.reward ω.2.2 Finset.univ ω.1 ω.2.1 ∧
    A.stoppingTime r Finset.univ ω.1 ω.2.1 = R.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 :=
  Policy.outcomes_eq_of_actions_eq _ _ _ _ _ _ _
    (fun i => mixedTrainingRule_decide Z d s width mix p ω.2.2 _ i _ _)

def mixedReward (P : Instance n) (Z : Reservoir n k × Seed → ℝ) (d s width mix : ℝ)
    (p : Reservoir n k × Seed) : ℝ :=
  ∫ ω : World n ((Unit × ℝ) × ℝ), (mixedAt Z d s width mix p).reward ω.2.2
    Finset.univ ω.1 ω.2.1 ∂P.worldLaw mixedLaw

def mixedDuration (P : Instance n) (Z : Reservoir n k × Seed → ℝ) (d s width mix : ℝ)
    (p : Reservoir n k × Seed) : ℝ :=
  (mixedAt Z d s width mix p).meanDuration P mixedLaw

def mixedReach (P : Instance n) (i : Fin n) (Z : Reservoir n k × Seed → ℝ)
    (d s width mix : ℝ) (p : Reservoir n k × Seed) : ℝ :=
  (mixedAt Z d s width mix p).reachProbability P mixedLaw i

theorem mixed_measurable (P : Instance n) {Z : Reservoir n k × Seed → ℝ}
    (hZ : Measurable Z) {d : ℝ} (hd : 0 ≤ d) (hz : ∀ p, d ≤ Z p) (s width mix : ℝ) :
    Measurable (mixedReward P Z d s width mix) ∧ Measurable (mixedDuration P Z d s width mix) ∧
      ∀ i, Measurable (mixedReach P i Z d s width mix) := by
  let H := mixedTrainingRule Z d s width mix
  let A := Reservoir n k × Seed
  let Ω := A × World n ((Unit × ℝ) × ℝ)
  let seed := fun r : Ω => ((r.1,r.2.2.2.1.2),r.2.2.2.2)
  let X := fun r : Ω => r.2.1
  let U := fun r : Ω => r.2.2.1
  have hM := mixedTrainingRule_measurable hZ hd hz s width mix
  have hs : Measurable seed := by unfold seed; fun_prop
  have hx (j : Fin n) : Measurable (fun r : Ω => X r j) := by unfold X; fun_prop
  have hu (j : Fin n) : Measurable (fun r : Ω => U r j) := by unfold U; fun_prop
  have hm := H.measurable_stoppingTime hM hs hx hu Finset.univ
  have hr := H.measurable_reward hM hs hx hu Finset.univ
  refine ⟨?_,?_,?_⟩
  · convert (hr.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw mixedLaw)).measurable using 1
    funext p
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (mixedTrainingRule_outcomes Z d s width mix p ω).1.symm)
  · convert (hm.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw mixedLaw)).measurable using 1
    funext p
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (mixedTrainingRule_outcomes Z d s width mix p ω).2.symm)
  · intro i
    have hq := H.measurable_reachIndicator hM hs hx hu i
    convert (hq.stronglyMeasurable.integral_prod_right' (ν := P.worldLaw mixedLaw)).measurable using 1
    funext p
    unfold mixedReach
    rw [Policy.reachProbability_eq_integral_indicator (mixedAt Z d s width mix p) (mixedRule_measurable _
      (totalEmpiricalInstance_integrable p.1) hd (hz p) s width mix)]
    apply integral_congr_ae
    filter_upwards with ω
    have heq := (mixedTrainingRule_outcomes Z d s width mix p ω).2
    simp only [Policy.reachIndicator,Policy.Reaches,H,seed,X,U,heq]
    split_ifs <;> rfl

end

end ProphetSecretary.FixedHorizon
