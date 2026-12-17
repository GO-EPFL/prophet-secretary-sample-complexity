import ProphetSecretary.Statistics.SharedPilotOrder
import ProphetSecretary.Probability.UniformHazard

/-!
# Shared-pilot quantile concentration

The scale probability is controlled directly in the same independent
uniform CDF coordinates as the cutoff. The two failure events need not
be independent.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability

private lemma uniformClock_Ioi (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    Instance.uniformClock.real (Ioi x)=1-x := by
  rw [← Set.compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,uniformClock_lowerCDF,
    min_eq_left hx.2,max_eq_left hx.1]

private lemma uniformClock_Ici (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    Instance.uniformClock.real (Ici x)=1-x := by
  have hSet : Ici x∩Icc (0:ℝ) 1=Icc x 1 := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
  rw [Instance.uniformClock,Measure.real,Measure.restrict_apply measurableSet_Ici,hSet,Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith only [hx.2])]

private lemma scale_lower_tail {m : ℕ} (hm : 1≤m) :
    (Instance.clocksLaw m).real {u | 1-sampleOrderStatistic (scaleRank m) (scaleRank_pos hm)
      (by simpa using scaleRank_le hm) u<1/512}≤Real.exp (-(m:ℝ)/8192) := by
  let E := {u : Fin m → ℝ | scaleRank m≤sampleEventCount (Ioi (511/512:ℝ)) u}
  have hSet : {u : Fin m → ℝ | 1-sampleOrderStatistic (scaleRank m) (scaleRank_pos hm)
      (by simpa using scaleRank_le hm) u<1/512}=E := by
    ext u
    let O := sampleOrderStatistic (scaleRank m) (scaleRank_pos hm)
      (show scaleRank m≤Fintype.card (Fin m) by simpa using scaleRank_le hm) u
    have he : (511/512:ℝ)<O ↔ scaleRank m≤sampleEventCount (Ioi (511/512:ℝ)) u :=
      lt_sampleOrderStatistic_iff _ _ _ _ _
    change 1-O<1/512 ↔ _
    exact (show (1-O<1/512) ↔ (511/512:ℝ)<O by constructor <;> intro h <;> linarith only [h]).trans he
  rw [hSet]
  exact sharedPilot_count_upper Instance.uniformClock measurableSet_Ioi m (scaleRank m)
    (scaleRank_lower m) (by rw [uniformClock_Ioi _ ⟨by norm_num,by norm_num⟩]; norm_num)

private lemma scale_upper_tail {m : ℕ} (hm : 768≤m) :
    (Instance.clocksLaw m).real {u | 1/128<1-sampleOrderStatistic (scaleRank m) (scaleRank_pos (by omega : 1≤m))
      (by simpa using scaleRank_le (by omega : 1≤m)) u}≤Real.exp (-(m:ℝ)/8192) := by
  let E := {u : Fin m → ℝ | sampleEventCount (Ici (127/128:ℝ)) u<scaleRank m}
  have hSet : {u : Fin m → ℝ | 1/128<1-sampleOrderStatistic (scaleRank m) (scaleRank_pos (by omega : 1≤m))
      (by simpa using scaleRank_le (by omega : 1≤m)) u}=E := by
    ext u
    let O := sampleOrderStatistic (scaleRank m) (scaleRank_pos (by omega : 1≤m))
      (show scaleRank m≤Fintype.card (Fin m) by simpa using scaleRank_le (by omega : 1≤m)) u
    have he : O<(127/128:ℝ) ↔ sampleEventCount (Ici (127/128:ℝ)) u<scaleRank m :=
      sampleOrderStatistic_lt_iff _ _ _ _ _
    change 1/128<1-O ↔ _
    exact (show (1/128<1-O) ↔ O<(127/128:ℝ) by constructor <;> intro h <;> linarith only [h]).trans he
  rw [hSet]
  exact sharedPilot_count_lower Instance.uniformClock measurableSet_Ici m (scaleRank m)
    (scaleRank_upper hm) (by rw [uniformClock_Ici _ ⟨by norm_num,by norm_num⟩]; norm_num)

lemma sharedPilot_exp_bound {m : ℕ} (hm : 268435456≤m) :
    2*Real.exp (-(m:ℝ)/8192)≤1/(m:ℝ) := by
  have hM : (268435456:ℝ)≤m := by exact_mod_cast hm
  have hm0 : (0:ℝ)<m := by linarith only [hM]
  have h := Real.pow_div_factorial_le_exp ((m:ℝ)/8192) (by positivity) 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
  have hQuad : 2*(m:ℝ)≤Real.exp ((m:ℝ)/8192) := by
    have hmul := mul_nonneg hm0.le (sub_nonneg.mpr hM)
    nlinarith only [h,hmul]
  rw [show -(m:ℝ)/8192=-((m:ℝ)/8192) by ring,Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.exp_pos _) hm0).mpr (by simpa only [one_mul] using hQuad)

noncomputable def scaleGoodUniform (m : ℕ) (hm : 1≤m) : Set (Fin m → ℝ) :=
  {u | 1/512≤1-sampleOrderStatistic (scaleRank m) (scaleRank_pos hm)
    (by simpa using scaleRank_le hm) u ∧
    1-sampleOrderStatistic (scaleRank m) (scaleRank_pos hm)
    (by simpa using scaleRank_le hm) u≤1/128}

lemma measurableSet_scaleGoodUniform (m : ℕ) (hm : 1≤m) : MeasurableSet (scaleGoodUniform m hm) := by
  have hs := (measurable_const (a:=(1:ℝ))).sub (measurable_sampleOrderStatistic (α:=ℝ) (scaleRank m) (scaleRank_pos hm)
    (show scaleRank m≤Fintype.card (Fin m) by simpa using scaleRank_le hm))
  exact (measurableSet_le measurable_const hs).inter (measurableSet_le hs measurable_const)

/-- The scale bracket holds with probability at least `1-1/m`, with
an explicit sample threshold independent of the number of offers. -/
theorem scaleGoodUniform_failure {m : ℕ} (hm : 268435456≤m) :
    (Instance.clocksLaw m).real (scaleGoodUniform m (by omega))ᶜ≤1/(m:ℝ) := by
  have hSet : (scaleGoodUniform m (by omega))ᶜ=
      {u | 1-sampleOrderStatistic (scaleRank m) (scaleRank_pos (by omega : 1≤m))
        (by simpa using scaleRank_le (by omega : 1≤m)) u<1/512} ∪
      {u | 1/128<1-sampleOrderStatistic (scaleRank m) (scaleRank_pos (by omega : 1≤m))
        (by simpa using scaleRank_le (by omega : 1≤m)) u} := by
    ext u
    simp only [scaleGoodUniform,Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_union,not_and_or,not_le]
  rw [hSet]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (scale_lower_tail (by omega : 1≤m)) (scale_upper_tail (by omega : 768≤m))).trans
      (by simpa only [two_mul] using sharedPilot_exp_bound hm))

end ProphetSecretary.Statistics.SharedPilot
