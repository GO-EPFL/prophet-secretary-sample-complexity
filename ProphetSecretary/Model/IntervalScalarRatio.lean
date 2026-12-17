import ProphetSecretary.Model.ScalarRatio

/-!
# Full-information scalar ratios on a coefficient interval

The positive lower coefficient makes the denominator positive even for
an auxiliary instance with zero expected maximum. The minimizing
coefficient is fixed from the true instance before any training data.
-/

open MeasureTheory Set
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Instance.intervalScalarRatio (P : Instance n) (lo hi : ℝ) : ℝ :=
  sInf (P.durationScalarRatio '' Icc lo hi)

lemma Instance.durationScalarRatio_continuousOn_interval (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi : ℝ} (hlo : 0<lo) :
    ContinuousOn P.durationScalarRatio (Icc lo hi) := by
  apply ((optimalScalarValue_durationWeight_continuousOn P hP zero_le_one).mono
    (fun _ hz => hlo.le.trans hz.1)).div
    (show ContinuousOn (fun z => P.expectedMaximum+z) (Icc lo hi) from by fun_prop)
  intro z hz
  exact ne_of_gt (by linarith only [P.expectedMaximum_nonnegative,hlo,hz.1])

/-- Existence is valid for arbitrary integrable nonnegative instances,
without requiring positive expected maximum. -/
theorem Instance.exists_intervalScalarRatio_minimizer (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi : ℝ} (hlo : 0<lo) (hlh : lo≤hi) :
    ∃ z∈Icc lo hi,P.intervalScalarRatio lo hi=P.durationScalarRatio z ∧
      ∀ z'∈Icc lo hi,P.durationScalarRatio z≤P.durationScalarRatio z' := by
  obtain ⟨z,hz,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlh)
    (P.durationScalarRatio_continuousOn_interval hP hlo)
  have hLeast : IsLeast (P.durationScalarRatio '' Icc lo hi) (P.durationScalarRatio z) := by
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨z',hz',rfl⟩
    exact hMin hz'
  exact ⟨z,hz,hLeast.csInf_eq,fun _ hz' => hMin hz'⟩

lemma Instance.intervalScalarRatio_le_at (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi z : ℝ}
    (hlo : 0<lo) (hz : z∈Icc lo hi) : P.intervalScalarRatio lo hi≤P.durationScalarRatio z := by
  obtain ⟨z',_hz',he,hMin⟩ := P.exists_intervalScalarRatio_minimizer hP hlo (hz.1.trans hz.2)
  rw [he]
  exact hMin z hz

lemma Instance.durationScalarRatio_bounds_of_pos (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0<z) :
    optimalCompetitiveRatio≤P.durationScalarRatio z ∧ P.durationScalarRatio z≤1 := by
  have hd : 0<P.expectedMaximum+z := by linarith only [P.expectedMaximum_nonnegative,hz]
  constructor
  · apply (le_div_iff₀ hd).mpr
    have h := globalScalar_inequality_of_integrable P hP zero_le_one hz.le
    simpa only [one_mul] using h
  · apply (div_le_one hd).mpr
    simpa only [one_mul] using optimalScalarValue_le_benchmark P hP zero_le_one hz.le

/-- `eq:calibration-ratio`: bounds for the interval full-information
ratio, distinct from the global competitive constant. -/
theorem Instance.intervalScalarRatio_bounds (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi : ℝ} (hlo : 0<lo) (hlh : lo≤hi) :
    optimalCompetitiveRatio≤P.intervalScalarRatio lo hi ∧ P.intervalScalarRatio lo hi≤1 := by
  obtain ⟨z,hz,he,_⟩ := P.exists_intervalScalarRatio_minimizer hP hlo hlh
  rw [he]
  exact P.durationScalarRatio_bounds_of_pos hP (hlo.trans_le hz.1)

lemma normalizedScalarGap_duration_identity (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0≤z) :
    (1+z)*normalizedScalarGap P (1/(1+z))=
      optimalScalarValue P 1 z-optimalCompetitiveRatio*(P.expectedMaximum+z) := by
  have hd : 1+z≠0 := ne_of_gt (by linarith only [hz])
  have hNorm := optimalScalarValue_normalize P hP hz
  have hC : 1-1/(1+z)=z/(1+z) := by field_simp; ring
  unfold normalizedScalarGap scalarGap
  rw [hC,hNorm]
  field_simp

/-- The exact reward decomposition, for any admissible competing
policy and any nonnegative coefficient. -/
theorem RandomizedPolicy.reward_gap_duration_identity (π : RandomizedPolicy n) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {z : ℝ} (hz : 0≤z) :
    π.expectedReward P-optimalCompetitiveRatio*P.expectedMaximum=
      (1+z)*normalizedScalarGap P (1/(1+z))-
      (optimalScalarValue P 1 z-π.scalarObjective P 1 z)-
      z*(π.expectedDuration P-optimalCompetitiveRatio) := by
  rw [normalizedScalarGap_duration_identity P hP hz,π.scalarObjective_eq P hP]
  ring

/-- The gap pays for using the interval ratio as the duration target.
This statement has no selected or training-dependent weight. -/
theorem Instance.intervalRatio_gap_absorption (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi z μ : ℝ}
    (hlo : 0<lo) (hz : z∈Icc lo hi) (hM : P.expectedMaximum≤1) (hμ : μ≤P.expectedMaximum) :
    μ*normalizedScalarGap P (1/(1+z))≤
      (1+z)*normalizedScalarGap P (1/(1+z))-z*(P.intervalScalarRatio lo hi-optimalCompetitiveRatio) := by
  have hz0 := hlo.trans_le hz.1
  have hDen : 0<P.expectedMaximum+z := by linarith only [P.expectedMaximum_nonnegative,hz0]
  have hUnit : 1/(1+z)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by linarith only [hz0] : 0<1+z)).mpr (by linarith only [hz0])⟩
  have hF := normalizedScalarGap_nonnegative P hP hUnit
  have hRatio := (le_div_iff₀ hDen).mp (P.intervalScalarRatio_le_at hP hlo hz)
  have hEq := normalizedScalarGap_duration_identity P hP hz0.le
  have hUpper : (P.intervalScalarRatio lo hi-optimalCompetitiveRatio)*(P.expectedMaximum+z)≤
      (1+z)*normalizedScalarGap P (1/(1+z)) := by
    change P.intervalScalarRatio lo hi*(P.expectedMaximum+z)≤optimalScalarValue P 1 z at hRatio
    nlinarith only [hEq,hRatio]
  have hScaled := mul_le_mul_of_nonneg_left hUpper hz0.le
  have hDesired : μ*(P.expectedMaximum+z)≤(1+z)*P.expectedMaximum := by
    have hμd := mul_le_mul_of_nonneg_right hμ hDen.le
    have hMM := mul_le_mul_of_nonneg_left hM P.expectedMaximum_nonnegative
    nlinarith only [hμd,hMM]
  have hFinal := mul_le_mul_of_nonneg_right hDesired hF
  have hMul : (μ*normalizedScalarGap P (1/(1+z)))*(P.expectedMaximum+z)≤
      ((1+z)*normalizedScalarGap P (1/(1+z))-z*(P.intervalScalarRatio lo hi-optimalCompetitiveRatio))*(P.expectedMaximum+z) := by
    nlinarith only [hScaled,hFinal]
  exact (mul_le_mul_iff_left₀ hDen).mp hMul

end ProphetSecretary.Model
