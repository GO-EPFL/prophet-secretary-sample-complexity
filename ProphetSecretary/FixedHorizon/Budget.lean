import ProphetSecretary.FixedHorizon.Benchmark
import ProphetSecretary.Model.Learner
import Mathlib.Order.Lattice.Nat

/-! # The least hard budget at a fixed horizon -/

open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

/-- The target is the same global constant at every horizon. -/
def feasible (n : ℕ) (ε : ℝ) (k : ℕ) : Prop :=
  ∃ L : Learner n k, L.Guarantees (optimalCompetitiveRatio - ε)

/-- Extended natural-valued so the definition also covers unattainable targets. -/
noncomputable def budget (n : ℕ) (ε : ℝ) : ℕ∞ :=
  sInf {b : ℕ∞ | ∃ k : ℕ, feasible n ε k ∧ b = k}

variable {n k : ℕ} {ε δ : ℝ}

theorem feasible_of_uniform (h : FeasibleBudget ε k) : feasible n ε k := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L n, hL n⟩

theorem feasible_mono_error (h : feasible n ε k) (hεδ : ε ≤ δ) :
    feasible n δ k := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun P hP => ?_⟩
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hεδ _) hP.2.le).trans (hL P hP)

theorem budget_le (h : feasible n ε k) : budget n ε ≤ (k : ℕ∞) :=
  sInf_le ⟨k, h, rfl⟩

theorem budget_attained (h : ∃ k, feasible n ε k) :
    budget n ε < ⊤ ∧ feasible n ε (budget n ε).toNat := by
  let b := sInf {k : ℕ | feasible n ε k}
  have hb : feasible n ε b := Nat.sInf_mem h
  have heq : budget n ε = (b : ℕ∞) := by
    refine le_antisymm (budget_le hb) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact_mod_cast (Nat.sInf_le (s := {k : ℕ | feasible n ε k}) hk)
  rw [heq, ENat.toNat_coe]
  exact ⟨lt_top_iff_ne_top.mpr (ENat.coe_ne_top _), hb⟩

theorem budget_antitone_error (n : ℕ) : Antitone (budget n) := by
  intro ε δ h
  apply le_sInf
  rintro _ ⟨k, hk, rfl⟩
  exact budget_le (feasible_mono_error hk h)

theorem learner_le_horizon {ρ : ℝ} (L : Learner n k) (h : L.Guarantees ρ)
    (hn : 0 < n) : ρ ≤ horizonRatio n := by
  apply le_csInf (ratios_nonempty hn)
  rintro _ ⟨P, hP, rfl⟩
  apply (le_div_iff₀ hP.2).mpr
  have hopt := scalarObjective_le_optimal (L.randomizedPolicy P) P hP.1
    (zero_le_one : (0:ℝ) ≤ 1) (le_refl (0 : ℝ))
  rw [RandomizedPolicy.scalarObjective_eq _ _ hP.1, one_mul, zero_mul, add_zero] at hopt
  exact (h P hP).trans hopt

/-- A fixed-horizon learner with a surplus gives a full-information surplus too. -/
lemma fixed_margin_le_horizon (hn : 0 < n) (h : feasible n (-δ) k) :
    δ ≤ horizonRatio n - optimalCompetitiveRatio := by
  obtain ⟨L, hL⟩ := h
  linarith only [learner_le_horizon L hL hn]

/-- With a single identity the learner accepts it on every outcome. -/
noncomputable def single : Learner 1 0 where
  Seed := Unit
  seedLaw := Measure.dirac ()
  request _ _ := none
  measurable_request := measurable_const
  decide _ _ _ _ _ _ := true
  measurable_decide := measurable_const

theorem single_reward (P : Instance 1) : single.expectedReward P = P.expectedMaximum := by
  let π := single.randomizedPolicy P
  let μ := P.worldLaw π.seedLaw
  have hfst : MeasurePreserving (fun ω : π.World => ω.1) μ P.valuesLaw :=
    measurePreserving_fst
  have heq : π.realizedReward =ᵐ[μ] (fun ω => Instance.maximum ω.1) := by
    filter_upwards [P.world_clocks_mem_unitInterval π.seedLaw,
      hfst.quasiMeasurePreserving.ae P.ae_nonnegative] with ω hu hx
    have hacc : (0 : Fin 1) ∈ π.rule.accepted ω.2.2 Finset.univ ω.1 ω.2.1 :=
      (π.rule.mem_accepted _ _ _ _ _).mpr ⟨Finset.mem_univ _, rfl⟩
    have htime : ω.2.1 0 = π.rule.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 := by
      refine le_antisymm ((π.rule.le_stoppingTime_iff _ _ _ _ _).mpr ⟨(hu 0).2, ?_⟩)
        (π.rule.stoppingTime_le_of_accepted _ _ _ _ _ hacc)
      intro i _
      rw [Subsingleton.elim i 0]
    have hsel : π.rule.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 0 :=
      ⟨⟨hacc, htime⟩, fun j _ => Fin.zero_le j⟩
    change π.rule.reward ω.2.2 Finset.univ ω.1 ω.2.1 = _
    rw [π.rule.reward_eq_of_actualSelects _ _ _ _ hsel]
    exact le_antisymm (Instance.le_maximum ω.1 0)
      (Instance.maximum_le ω.1 (hx 0) (fun i => by rw [Subsingleton.elim i 0]))
  change (∫ ω, π.realizedReward ω ∂μ) = P.expectedMaximum
  rw [integral_congr_ae heq]
  have hm := integral_map (μ := μ) hfst.measurable.aemeasurable
    Instance.measurable_maximum.aestronglyMeasurable
  rw [hfst.map_eq] at hm
  exact hm.symm

theorem single_budget (hε : 0 ≤ ε) : budget 1 ε = 0 := by
  have h : feasible 1 ε 0 := by
    refine ⟨single, fun P hP => ?_⟩
    rw [single_reward]
    exact mul_le_of_le_one_left hP.2.le ((sub_le_self _ hε).trans optimalCompetitiveRatio_le_one)
  exact nonpos_iff_eq_zero.mp (by simpa using budget_le h)

end ProphetSecretary.FixedHorizon
