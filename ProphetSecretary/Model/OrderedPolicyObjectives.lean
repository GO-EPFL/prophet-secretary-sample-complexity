import ProphetSecretary.Model.OrderedPolicyPair
import ProphetSecretary.Model.ScalarObjectiveBounds
import ProphetSecretary.Model.LawEndpointRegularity
import Mathlib.Probability.HasLaw

/-!
# Scalar objectives of earlier and later stopping

The two new policies have the original stopped reward-duration pairs in
chronological order. Their independent joint seed does not reveal future
offers or clocks.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def RandomizedPolicy.earlier (π ρ : RandomizedPolicy n) : RandomizedPolicy n where
  Seed := π.Seed × ρ.Seed
  seedLaw := π.seedLaw.prod ρ.seedLaw
  rule := π.rule.earlier ρ.rule
  measurable_rule := π.rule.earlier_isMeasurable ρ.rule π.measurable_rule ρ.measurable_rule

noncomputable def RandomizedPolicy.later (π ρ : RandomizedPolicy n) : RandomizedPolicy n where
  Seed := π.Seed × ρ.Seed
  seedLaw := π.seedLaw.prod ρ.seedLaw
  rule := π.rule.later ρ.rule
  measurable_rule := π.rule.later_isMeasurable ρ.rule π.measurable_rule ρ.measurable_rule

abbrev RandomizedPolicy.PairWorld (π ρ : RandomizedPolicy n) :=
  (Fin n → ℝ) × ((Fin n → ℝ) × (π.Seed × ρ.Seed))

noncomputable def RandomizedPolicy.pairWorldLaw (π ρ : RandomizedPolicy n) (P : Instance n) :
    Measure (π.PairWorld ρ) := P.worldLaw (π.seedLaw.prod ρ.seedLaw)

instance RandomizedPolicy.pairWorldLaw_probability (π ρ : RandomizedPolicy n) (P : Instance n) :
    IsProbabilityMeasure (π.pairWorldLaw ρ P) := by unfold pairWorldLaw; infer_instance

def RandomizedPolicy.pairWorldLeft (π ρ : RandomizedPolicy n) (ω : π.PairWorld ρ) : π.World :=
  (ω.1,ω.2.1,ω.2.2.1)

def RandomizedPolicy.pairWorldRight (π ρ : RandomizedPolicy n) (ω : π.PairWorld ρ) : ρ.World :=
  (ω.1,ω.2.1,ω.2.2.2)

lemma RandomizedPolicy.pairWorldLeft_measurePreserving (π ρ : RandomizedPolicy n) (P : Instance n) :
    MeasurePreserving (π.pairWorldLeft ρ) (π.pairWorldLaw ρ P) (P.worldLaw π.seedLaw) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod measurePreserving_fst)

lemma RandomizedPolicy.pairWorldRight_measurePreserving (π ρ : RandomizedPolicy n) (P : Instance n) :
    MeasurePreserving (π.pairWorldRight ρ) (π.pairWorldLaw ρ P) (P.worldLaw ρ.seedLaw) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod measurePreserving_snd)

/-- Mean absolute stopping-time difference on the same online trajectory. -/
noncomputable def RandomizedPolicy.expectedDurationDifference (π ρ : RandomizedPolicy n) (P : Instance n) : ℝ :=
  ∫ ω, |π.realizedDuration (π.pairWorldLeft ρ ω)-ρ.realizedDuration (π.pairWorldRight ρ ω)|
    ∂π.pairWorldLaw ρ P

lemma RandomizedPolicy.integrable_pairDurationDifference (π ρ : RandomizedPolicy n) (P : Instance n) :
    Integrable (fun ω => |π.realizedDuration (π.pairWorldLeft ρ ω)-ρ.realizedDuration (π.pairWorldRight ρ ω)|)
      (π.pairWorldLaw ρ P) :=
  (((π.pairWorldLeft_measurePreserving ρ P).integrable_comp_of_integrable (π.integrable_realizedDuration P)).sub
    ((π.pairWorldRight_measurePreserving ρ P).integrable_comp_of_integrable (ρ.integrable_realizedDuration P))).abs

lemma RandomizedPolicy.expectedDurationDifference_nonnegative (π ρ : RandomizedPolicy n) (P : Instance n) :
    0≤π.expectedDurationDifference ρ P := integral_nonneg (fun _ => abs_nonneg _)

lemma RandomizedPolicy.expectedDurationDifference_le_one (π ρ : RandomizedPolicy n) (P : Instance n) :
    π.expectedDurationDifference ρ P≤1 := by
  have h := integral_mono_ae (π.integrable_pairDurationDifference ρ P) (integrable_const (1:ℝ))
    (show ∀ᵐ ω ∂π.pairWorldLaw ρ P,
      |π.realizedDuration (π.pairWorldLeft ρ ω)-ρ.realizedDuration (π.pairWorldRight ρ ω)|≤1 by
      filter_upwards [P.worldTime_mem_unitInterval (π.seedLaw.prod ρ.seedLaw) (π.rule.earlier ρ.rule) Finset.univ,
        P.world_clocks_mem_unitInterval (π.seedLaw.prod ρ.seedLaw)] with ω _ hu
      have hp := π.rule.stoppingTime_nonneg ω.2.2.1 Finset.univ ω.1 ω.2.1 (fun j => (hu j).1)
      have hq := ρ.rule.stoppingTime_nonneg ω.2.2.2 Finset.univ ω.1 ω.2.1 (fun j => (hu j).1)
      have hp1 := π.rule.stoppingTime_le_one ω.2.2.1 Finset.univ ω.1 ω.2.1
      have hq1 := ρ.rule.stoppingTime_le_one ω.2.2.2 Finset.univ ω.1 ω.2.1
      change |π.rule.stoppingTime ω.2.2.1 Finset.univ ω.1 ω.2.1-
        ρ.rule.stoppingTime ω.2.2.2 Finset.univ ω.1 ω.2.1|≤1
      exact abs_le.mpr ⟨by linarith only [hp,hq1],by linarith only [hp1,hq]⟩)
  simpa only [expectedDurationDifference,integral_const,probReal_univ,smul_eq_mul,one_mul] using h

lemma RandomizedPolicy.orderedPair_expectedReward_sum (π ρ : RandomizedPolicy n) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) :
    (π.earlier ρ).expectedReward P+(π.later ρ).expectedReward P=
      π.expectedReward P+ρ.expectedReward P := by
  let μ := π.pairWorldLaw ρ P
  have h₁ : Integrable (fun ω : π.PairWorld ρ => π.realizedReward (π.pairWorldLeft ρ ω)) μ :=
    (π.pairWorldLeft_measurePreserving ρ P).integrable_comp_of_integrable (π.integrable_realizedReward P hP)
  have h₂ : Integrable (fun ω : π.PairWorld ρ => ρ.realizedReward (π.pairWorldRight ρ ω)) μ :=
    (π.pairWorldRight_measurePreserving ρ P).integrable_comp_of_integrable (ρ.integrable_realizedReward P hP)
  have he : ∫ ω : π.PairWorld ρ, (π.earlier ρ).realizedReward ω+(π.later ρ).realizedReward ω ∂μ =
      ∫ ω, π.realizedReward (π.pairWorldLeft ρ ω)+ρ.realizedReward (π.pairWorldRight ρ ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [P.world_clocks_distinct (π.seedLaw.prod ρ.seedLaw),
      P.world_clocks_lt_one_ae (π.seedLaw.prod ρ.seedLaw)] with ω hu hu1
    exact π.rule.orderedPair_reward_sum ρ.rule ω.2.2.1 ω.2.2.2 ω.1 ω.2.1 hu hu1
  have heI : Integrable (fun ω : π.PairWorld ρ => (π.earlier ρ).realizedReward ω) μ :=
    (π.earlier ρ).integrable_realizedReward P hP
  have hlI : Integrable (fun ω : π.PairWorld ρ => (π.later ρ).realizedReward ω) μ :=
    (π.later ρ).integrable_realizedReward P hP
  rw [integral_add heI hlI,integral_add h₁ h₂] at he
  have hLeft : (∫ ω : π.PairWorld ρ, π.realizedReward (π.pairWorldLeft ρ ω) ∂μ)=π.expectedReward P := by
    exact (π.pairWorldLeft_measurePreserving ρ P).hasLaw.integral_comp π.measurable_realizedReward.aestronglyMeasurable
  have hRight : (∫ ω : π.PairWorld ρ, ρ.realizedReward (π.pairWorldRight ρ ω) ∂μ)=ρ.expectedReward P := by
    exact (π.pairWorldRight_measurePreserving ρ P).hasLaw.integral_comp ρ.measurable_realizedReward.aestronglyMeasurable
  change (π.earlier ρ).expectedReward P+(π.later ρ).expectedReward P=_ at he
  exact he.trans (congrArg₂ (·+·) hLeft hRight)

lemma RandomizedPolicy.orderedPair_expectedDuration_sum (π ρ : RandomizedPolicy n) (P : Instance n) :
    (π.earlier ρ).expectedDuration P+(π.later ρ).expectedDuration P=
      π.expectedDuration P+ρ.expectedDuration P := by
  let μ := π.pairWorldLaw ρ P
  have h₁ : Integrable (fun ω : π.PairWorld ρ => π.realizedDuration (π.pairWorldLeft ρ ω)) μ :=
    (π.pairWorldLeft_measurePreserving ρ P).integrable_comp_of_integrable (π.integrable_realizedDuration P)
  have h₂ : Integrable (fun ω : π.PairWorld ρ => ρ.realizedDuration (π.pairWorldRight ρ ω)) μ :=
    (π.pairWorldRight_measurePreserving ρ P).integrable_comp_of_integrable (ρ.integrable_realizedDuration P)
  have he : ∫ ω : π.PairWorld ρ, (π.earlier ρ).realizedDuration ω+(π.later ρ).realizedDuration ω ∂μ =
      ∫ ω, π.realizedDuration (π.pairWorldLeft ρ ω)+ρ.realizedDuration (π.pairWorldRight ρ ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [P.world_clocks_distinct (π.seedLaw.prod ρ.seedLaw)] with ω hu
    change (π.rule.earlier ρ.rule).stoppingTime (ω.2.2.1,ω.2.2.2) Finset.univ ω.1 ω.2.1+
      (π.rule.later ρ.rule).stoppingTime (ω.2.2.1,ω.2.2.2) Finset.univ ω.1 ω.2.1=_
    rw [π.rule.earlier_stoppingTime,π.rule.later_stoppingTime _ _ _ _ _ hu,min_add_max]
    rfl
  have heI : Integrable (fun ω : π.PairWorld ρ => (π.earlier ρ).realizedDuration ω) μ :=
    (π.earlier ρ).integrable_realizedDuration P
  have hlI : Integrable (fun ω : π.PairWorld ρ => (π.later ρ).realizedDuration ω) μ :=
    (π.later ρ).integrable_realizedDuration P
  rw [integral_add heI hlI,integral_add h₁ h₂] at he
  have hLeft : (∫ ω : π.PairWorld ρ, π.realizedDuration (π.pairWorldLeft ρ ω) ∂μ)=π.expectedDuration P := by
    exact (π.pairWorldLeft_measurePreserving ρ P).hasLaw.integral_comp π.measurable_realizedDuration.aestronglyMeasurable
  have hRight : (∫ ω : π.PairWorld ρ, ρ.realizedDuration (π.pairWorldRight ρ ω) ∂μ)=ρ.expectedDuration P := by
    exact (π.pairWorldRight_measurePreserving ρ P).hasLaw.integral_comp ρ.measurable_realizedDuration.aestronglyMeasurable
  change (π.earlier ρ).expectedDuration P+(π.later ρ).expectedDuration P=_ at he
  exact he.trans (congrArg₂ (·+·) hLeft hRight)

lemma RandomizedPolicy.expectedDurationDifference_eq (π ρ : RandomizedPolicy n) (P : Instance n) :
    π.expectedDurationDifference ρ P=(π.later ρ).expectedDuration P-(π.earlier ρ).expectedDuration P := by
  unfold expectedDurationDifference expectedDuration
  have heI : Integrable (fun ω : π.PairWorld ρ => (π.earlier ρ).realizedDuration ω) (π.pairWorldLaw ρ P) :=
    (π.earlier ρ).integrable_realizedDuration P
  have hlI : Integrable (fun ω : π.PairWorld ρ => (π.later ρ).realizedDuration ω) (π.pairWorldLaw ρ P) :=
    (π.later ρ).integrable_realizedDuration P
  change _=(∫ ω : π.PairWorld ρ, (π.later ρ).realizedDuration ω ∂π.pairWorldLaw ρ P)-
    ∫ ω : π.PairWorld ρ, (π.earlier ρ).realizedDuration ω ∂π.pairWorldLaw ρ P
  rw [← integral_sub hlI heI]
  apply integral_congr_ae
  filter_upwards [P.world_clocks_distinct (π.seedLaw.prod ρ.seedLaw)] with ω hu
  exact (π.rule.orderedPair_duration_difference ρ.rule ω.2.2.1 ω.2.2.2 ω.1 ω.2.1 hu).symm

/-- The earlier/later payoff comparison before applying curvature. -/
theorem RandomizedPolicy.durationDifference_valueComparison (π ρ : RandomizedPolicy n) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c h : ℝ} (hw : 0≤w) (hc : 0≤c-h) (hplus : 0≤c+h) :
    h*π.expectedDurationDifference ρ P≤
      optimalScalarValue P w (c+h)+optimalScalarValue P w (c-h)-
        π.scalarObjective P w c-ρ.scalarObjective P w c := by
  have he := scalarObjective_le_optimal (π.earlier ρ) P hP hw hc
  have hl := scalarObjective_le_optimal (π.later ρ) P hP hw hplus
  have hR := π.orderedPair_expectedReward_sum ρ P hP
  have hT := π.orderedPair_expectedDuration_sum ρ P
  rw [π.expectedDurationDifference_eq ρ P]
  rw [RandomizedPolicy.scalarObjective_eq _ P hP] at he hl
  rw [π.scalarObjective_eq P hP,ρ.scalarObjective_eq P hP]
  have hs : (π.earlier ρ).scalarObjective P w (c-h)+(π.later ρ).scalarObjective P w (c+h)=
      π.scalarObjective P w c+ρ.scalarObjective P w c+
        h*((π.later ρ).expectedDuration P-(π.earlier ρ).expectedDuration P) := by
    rw [RandomizedPolicy.scalarObjective_eq _ P hP,RandomizedPolicy.scalarObjective_eq _ P hP,
      RandomizedPolicy.scalarObjective_eq _ P hP,RandomizedPolicy.scalarObjective_eq _ P hP]
    nlinarith only [congrArg (fun x => w*x) hR,congrArg (fun x => c*x) hT]
  rw [RandomizedPolicy.scalarObjective_eq _ P hP,RandomizedPolicy.scalarObjective_eq _ P hP,
    RandomizedPolicy.scalarObjective_eq _ P hP,RandomizedPolicy.scalarObjective_eq _ P hP] at hs
  linarith only [he,hl,hs]

end ProphetSecretary.Model
