import ProphetSecretary.Model.CompetitiveBasic
import ProphetSecretary.Model.ZeroSimulationProbability

/-!
# Full-information benchmark at one horizon

The infimum defining the fixed-horizon ratio ranges over the original
independent-instance model. Padding with observable zero identities is
implemented by an independent simulation of their clocks.
-/

open MeasureTheory Set
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model

def rewardRatios (n : ℕ) : Set ℝ :=
  {r | ∃ P : Instance n, P.HasPositiveFiniteMaximum ∧
    r = optimalScalarValue P 1 0 / P.expectedMaximum}

noncomputable def horizonRatio (n : ℕ) : ℝ := sInf (rewardRatios n)

variable {n m : ℕ}

lemma ratios_bddBelow (n : ℕ) : BddBelow (rewardRatios n) := by
  refine ⟨optimalCompetitiveRatio, ?_⟩
  rintro r ⟨P, hP, rfl⟩
  exact optimalCompetitiveRatio_le_instance P hP

lemma ratios_nonempty (hn : 0 < n) : (rewardRatios n).Nonempty := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : (unitOfferInstance.appendZeros k).HasPositiveFiniteMaximum :=
    ⟨unitOfferInstance.appendZeros_integrable_maximum k unitOfferInstance_positiveFinite.1,
      by rw [Instance.appendZeros_expectedMaximum]; exact unitOfferInstance_positiveFinite.2⟩
  exact ⟨_, _, h, rfl⟩

theorem ratio_le_instance (P : Instance n) (hP : P.HasPositiveFiniteMaximum) :
    horizonRatio n ≤ optimalScalarValue P 1 0 / P.expectedMaximum :=
  csInf_le (ratios_bddBelow n) ⟨P, hP, rfl⟩

theorem global_le_horizon (hn : 0 < n) :
    optimalCompetitiveRatio ≤ horizonRatio n := by
  refine le_csInf (ratios_nonempty hn) ?_
  rintro r ⟨P, hP, rfl⟩
  exact optimalCompetitiveRatio_le_instance P hP

theorem horizon_le_one (hn : 0 < n) : horizonRatio n ≤ 1 := by
  obtain ⟨_, P, hP, rfl⟩ := ratios_nonempty hn
  exact (ratio_le_instance P hP).trans (instanceCompetitiveRatio_mem_unitInterval P hP).2

theorem horizon_antitone (hn : 0 < n) (hnm : n ≤ m) :
    horizonRatio m ≤ horizonRatio n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine le_csInf (ratios_nonempty hn) ?_
  rintro r ⟨P, hP, rfl⟩
  have hp : (P.appendZeros k).HasPositiveFiniteMaximum :=
    ⟨P.appendZeros_integrable_maximum k hP.1,
      by rw [Instance.appendZeros_expectedMaximum]; exact hP.2⟩
  refine (ratio_le_instance _ hp).trans ?_
  rw [Instance.appendZeros_expectedMaximum]
  apply div_le_div_of_nonneg_right _ hP.2.le
  apply csSup_le (scalarValues_nonempty (P.appendZeros k) 1 0)
  rintro v ⟨π, rfl⟩
  exact (π.scalarObjective_le_simulateZeros P hP.1 le_rfl).trans
    (scalarObjective_le_optimal π.simulateZeros P hP.1 zero_le_one le_rfl)

theorem global_eq_inf_horizons :
    optimalCompetitiveRatio = sInf (horizonRatio '' Set.Ioi 0) := by
  have hne : (horizonRatio '' Set.Ioi 0).Nonempty := ⟨_, 1, Nat.one_pos, rfl⟩
  have hlower : optimalCompetitiveRatio ∈ lowerBounds (horizonRatio '' Set.Ioi 0) := by
    rintro r ⟨l, hl, rfl⟩
    exact global_le_horizon hl
  refine le_antisymm (le_csInf hne hlower) ?_
  apply le_csInf competitiveRatios_nonempty
  rintro r ⟨l, P, hP, rfl⟩
  have hl : 0 < l := by
    by_contra! hl
    have he := Nat.eq_zero_of_le_zero hl
    subst l
    have hb := P.expectedMaximum_le_totalFirstMoment hP.1
    simp [Instance.totalFirstMoment] at hb
    exact (not_lt.mpr hb) hP.2
  exact (csInf_le ⟨_, hlower⟩ ⟨l, hl, rfl⟩).trans (ratio_le_instance P hP)

end ProphetSecretary.FixedHorizon
