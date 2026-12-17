import ProphetSecretary.Statistics.TrueDesignFutureComparison
import ProphetSecretary.Statistics.TrueDesignUniformEnvelope
import ProphetSecretary.Probability.CountableConditionalMaximum
import ProphetSecretary.Probability.PendingStateLeftLimit
import ProphetSecretary.Probability.RationalObservationTimes
import ProphetSecretary.Statistics.RestrictedTrainingState

/-! # Pure second moments for all future true-design value errors

The terminal variable is the common true-design prefix envelope. Conditional
expectation over pending clocks and the countable Doob maximum retain its
value-localized second moment without an additive inverse-square term.
-/
open MeasureTheory Set Filter
open scoped Classical Topology
namespace ProphetSecretary.Model
variable {n k : ℕ} [NeZero k]

lemma Instance.measurable_trueDesignUniformPrefixEnvelope (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (lo hi : ℝ) :
    Measurable (P.trueDesignUniformPrefixEnvelope k lo hi) :=
  ProphetSecretary.Analysis.measurable_dyadicSupremum (P.measurable_trueDesignIntervalEnvelope hP lo hi)

lemma Instance.trueDesignUniformPrefixEnvelope_nonnegative (P : Instance n) (lo hi : ℝ)
    (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : 0≤P.trueDesignUniformPrefixEnvelope k lo hi q :=
  ProphetSecretary.Analysis.dyadicSupremum_nonnegative _ _

lemma Instance.trueDesignUniformPrefixEnvelope_bounded (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (lo hi : ℝ) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),P.trueDesignUniformPrefixEnvelope k lo hi q≤n := by
  have h := P.trueDesignIntervalEnvelope_bounded (k:=k) hbound lo hi
  exact h.mono fun q hq => (ProphetSecretary.Analysis.dyadicSupremum_mem_Icc (Nat.cast_nonneg n) q (fun t _ => hq t)).2

lemma Instance.integrable_trueDesignUniformPrefixEnvelope (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (lo hi : ℝ) :
    Integrable (P.trueDesignUniformPrefixEnvelope k lo hi) ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) := by
  apply Integrable.of_bound (P.measurable_trueDesignUniformPrefixEnvelope (P.integrable_maximum_of_bounded hbound) lo hi).aestronglyMeasurable n
  filter_upwards [P.trueDesignUniformPrefixEnvelope_bounded (k:=k) hbound lo hi] with q hq
  rw [Real.norm_eq_abs,abs_of_nonneg (P.trueDesignUniformPrefixEnvelope_nonnegative lo hi q)]
  exact hq

theorem Instance.trueDesign_future_value_error_le_condExp (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {lo hi t : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
    let E := P.trueDesignUniformPrefixEnvelope k lo hi
    ∀ᵐ q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) ∂μ,
      ∀ z ∈ Icc lo hi,
        |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
            (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
          P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
          2 * μ[E | ProphetSecretary.Probability.dataClockHistorySigma ((Fin n × Fin k) → ℝ) n t] q := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let E := P.trueDesignUniformPrefixEnvelope k lo hi
  have hP := P.integrable_maximum_of_bounded hbound
  have hEm : Measurable E := P.measurable_trueDesignUniformPrefixEnvelope hP lo hi
  have hEI : Integrable E μ := P.integrable_trueDesignUniformPrefixEnvelope hbound lo hi
  have hMP := ProphetSecretary.Probability.resampleDataClocks_measurePreserving (n := n)
    (P.trainingCoordinateLaw k) ht0 ht1
  have hRI := hMP.integrable_comp_of_integrable hEI
  have hdom := hMP.quasiMeasurePreserving.ae
    (P.trueDesignUniformPrefixEnvelope_dominates (k := k) hbound hlo hlohi)
  have hCE := ProphetSecretary.Probability.condExp_dataClockHistory (n := n) (P.trainingCoordinateLaw k) ht0 ht1 hEm hEI
  filter_upwards [Measure.ae_ae_of_ae_prod hdom, hRI.prod_right_ae, hCE] with q hq hInt hce
  intro z hz
  let Q := totalEmpiricalInstance (reservoirCoordinates.symm q.1)
  have hQ := totalEmpiricalInstance_integrable (reservoirCoordinates.symm q.1)
  have hz0 : 0 ≤ z := hlo.trans hz.1
  have hv := ProphetSecretary.Probability.abs_value_difference_pending_le_refreshPrefix P Q hP hQ
    ht1 (by norm_num : (0:ℝ)<1) hz0 q.2
  rw [abs_sub_comm] at hv
  have hI : Integrable (fun v => P.residualPrefixEnvelope Q 1 z
      (ProphetSecretary.Probability.refreshClocks t (q.2,v))) (Instance.clocksLaw n) :=
    P.integrable_residualPrefixEnvelope_comp Q hP hQ (by norm_num : (0:ℝ)<1) hz0 _ _
      ((ProphetSecretary.Probability.measurable_refreshClocks t).comp (measurable_const.prodMk measurable_id))
  have hmean := integral_mono_ae hI hInt (hq.mono (fun v hv => hv z hz))
  have hfinal := hv.trans (mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 2))
  rw [hce]
  exact hfinal

noncomputable def Instance.trueDesignCountableFutureError (P : Instance n) (k : ℕ) [NeZero k]
    (lo hi : ℝ) (τ : ℕ → ℝ) : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ :=
  fun q => 2 * ProphetSecretary.Probability.countableConditionalMaximum
    ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))
    (ProphetSecretary.Probability.dataClockHistoryFiltration ((Fin n × Fin k) → ℝ) n)
    (P.trueDesignUniformPrefixEnvelope k lo hi) τ q

lemma Instance.measurable_trueDesignCountableFutureError (P : Instance n)
    (lo hi : ℝ) (τ : ℕ → ℝ) : Measurable (P.trueDesignCountableFutureError k lo hi τ) :=
  (ProphetSecretary.Probability.measurable_countableConditionalMaximum _ _ _ _).const_mul 2

lemma Instance.trueDesignCountableFutureError_nonnegative (P : Instance n)
    (lo hi : ℝ) (τ : ℕ → ℝ) (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) :
    0 ≤ P.trueDesignCountableFutureError k lo hi τ q :=
  mul_nonneg (by norm_num) (ProphetSecretary.Probability.countableConditionalMaximum_nonnegative _ _ _ _ _)

/-- Common domination also applies when z is selected from the training array. -/
theorem Instance.trueDesignCountableFutureError_dominates (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (τ : ℕ → ℝ) (hτ : ∀ j, τ j ∈ Ico (0 : ℝ) 1) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n), ∀ j, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet (τ j) q.2) (1-τ j) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet (τ j) q.2) (1-τ j) 1 z| ≤
      P.trueDesignCountableFutureError k lo hi τ q := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let ℱ := ProphetSecretary.Probability.dataClockHistoryFiltration ((Fin n × Fin k) → ℝ) n
  let E := P.trueDesignUniformPrefixEnvelope k lo hi
  have hb : ∀ᵐ q ∂μ, ‖E q‖ ≤ (n : ℝ) := by
    filter_upwards [P.trueDesignUniformPrefixEnvelope_bounded (k := k) hbound lo hi] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (P.trueDesignUniformPrefixEnvelope_nonnegative lo hi q)]
    exact hq
  have hmax := ProphetSecretary.Probability.countableConditionalMaximum_dominates μ ℱ E τ (Nat.cast_nonneg n) hb
  have hevery : ∀ᵐ q ∂μ, ∀ j, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet (τ j) q.2) (1-τ j) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet (τ j) q.2) (1-τ j) 1 z| ≤
        2 * μ[E | ℱ (τ j)] q :=
    ae_all_iff.mpr fun j => P.trueDesign_future_value_error_le_condExp hbound hlo hlohi (hτ j).1 (hτ j).2
  filter_upwards [hmax, hevery] with q hq herror
  intro j z hz
  exact (herror j z hz).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hq j)) (by norm_num))


lemma Instance.trueDesignCountableFutureError_secondMoment (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (lo hi : ℝ) (τ : ℕ → ℝ) :
    Integrable (fun q => P.trueDesignCountableFutureError k lo hi τ q^2)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ q,P.trueDesignCountableFutureError k lo hi τ q^2 ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤
      16*∫ q,P.trueDesignUniformPrefixEnvelope k lo hi q^2 ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n) := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let ℱ := ProphetSecretary.Probability.dataClockHistoryFiltration ((Fin n × Fin k) → ℝ) n
  let E := P.trueDesignUniformPrefixEnvelope k lo hi
  have hn (q) : ‖E q‖=E q := by rw [Real.norm_eq_abs,abs_of_nonneg (P.trueDesignUniformPrefixEnvelope_nonnegative lo hi q)]
  have hb : ∀ᵐ q ∂μ,‖E q‖≤n := by simpa only [hn] using P.trueDesignUniformPrefixEnvelope_bounded (k:=k) hbound lo hi
  have hI : Integrable (fun q => ‖E q‖^2) μ := by
    simp only [hn]
    apply Integrable.of_bound ((P.measurable_trueDesignUniformPrefixEnvelope (P.integrable_maximum_of_bounded hbound) lo hi).pow_const 2).aestronglyMeasurable ((n:ℝ)^2)
    filter_upwards [hb] with q hq
    have hh := pow_le_pow_left₀ (norm_nonneg (E q)) hq 2
    rw [hn] at hh
    change |E q^2| ≤ (n:ℝ)^2
    rw [abs_of_nonneg (sq_nonneg (E q))]
    exact hh
  have h := ProphetSecretary.Probability.countableConditionalMaximum_moment μ ℱ E τ (Nat.cast_nonneg n) hb (Or.inl rfl) hI
  have he : (fun q => P.trueDesignCountableFutureError k lo hi τ q^2)=
      fun q => 4*ProphetSecretary.Probability.countableConditionalMaximum μ ℱ E τ q^2 := by
    funext q
    dsimp only [Instance.trueDesignCountableFutureError]
    ring
  rw [he]
  refine ⟨h.1.const_mul 4,?_⟩
  rw [integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ)≤4)
  simpa [hn, μ, E, ←mul_assoc, show (4:ℝ)*4=16 by norm_num] using hm

noncomputable def Instance.trueDesignFutureError (P : Instance n) (k : ℕ) [NeZero k]
    (lo hi : ℝ) := P.trueDesignCountableFutureError k lo hi ProphetSecretary.Probability.rationalObservationTime

lemma Instance.measurable_trueDesignFutureError (P : Instance n) (lo hi : ℝ) :
    Measurable (P.trueDesignFutureError k lo hi) := P.measurable_trueDesignCountableFutureError _ _ _

/-- The complete-path suffix comparison in `upstat:suffix`, uniform over every
later state and all interval weights on the same training/clock outcome. -/
theorem Instance.trueDesignFutureError_dominates (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignFutureError k lo hi q := by
  have hb := P.trueDesignCountableFutureError_dominates (k := k) hbound hlo hlohi
    ProphetSecretary.Probability.rationalObservationTime ProphetSecretary.Probability.rationalObservationTime_mem
  have hP := P.integrable_maximum_of_bounded hbound
  filter_upwards [hb] with q hq
  intro t ht z hz
  let Q := totalEmpiricalInstance (reservoirCoordinates.symm q.1)
  have hQ := totalEmpiricalInstance_integrable (reservoirCoordinates.symm q.1)
  have hz0 : 0 ≤ z := hlo.trans hz.1
  let F : ℝ → ℝ := fun s => |Q.continuationValue (ProphetSecretary.Probability.pendingClockSet s q.2)
      (max 0 (1-s)) 1 z - P.continuationValue (ProphetSecretary.Probability.pendingClockSet s q.2) (max 0 (1-s)) 1 z|
  have hF : Tendsto F (𝓝[<] t) (𝓝 (F t)) :=
    continuous_abs.continuousAt.tendsto.comp
      ((ProphetSecretary.Probability.pendingContinuationValue_tendsto_left Q hQ hz0 q.2 t).sub
        (ProphetSecretary.Probability.pendingContinuationValue_tendsto_left P hP hz0 q.2 t))
  have hall : ∀ j, F (ProphetSecretary.Probability.rationalObservationTime j) ≤ P.trueDesignFutureError k lo hi q := by
    intro j
    have hj := ProphetSecretary.Probability.rationalObservationTime_mem j
    change |Q.continuationValue _ (max 0 (1-ProphetSecretary.Probability.rationalObservationTime j)) 1 z -
      P.continuationValue _ (max 0 (1-ProphetSecretary.Probability.rationalObservationTime j)) 1 z| ≤ _
    rw [max_eq_right (sub_nonneg.mpr hj.2.le)]
    exact hq j z hz
  have he : F t ≤ P.trueDesignFutureError k lo hi q := by
    by_cases ht0 : t = 0
    · have hzero := ProphetSecretary.Probability.rationalObservationTime_covers (0 : ℚ)
        (by norm_num : ((0 : ℚ) : ℝ) ∈ Ico (0 : ℝ) 1)
      have h := hall (Encodable.encode (0 : ℚ))
      simpa only [hzero, Rat.cast_zero, ht0] using h
    · exact ProphetSecretary.Probability.le_of_rationalObservationTime_left_limit
        (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2 hF hall
  change |Q.continuationValue _ (1-t) 1 z - P.continuationValue _ (1-t) 1 z| ≤ _
  simpa only [F, max_eq_right (sub_nonneg.mpr ht.2)] using he


lemma Instance.trueDesignFutureError_nonnegative (P : Instance n) (lo hi : ℝ)
    (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : 0≤P.trueDesignFutureError k lo hi q :=
  P.trueDesignCountableFutureError_nonnegative lo hi _ q

lemma Instance.trueDesignFutureError_bounded (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) (lo hi : ℝ) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),P.trueDesignFutureError k lo hi q≤2*(n:ℝ) := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let ℱ := ProphetSecretary.Probability.dataClockHistoryFiltration ((Fin n × Fin k) → ℝ) n
  let E := P.trueDesignUniformPrefixEnvelope k lo hi
  have hb : ∀ᵐ q ∂μ,‖E q‖≤n := by
    filter_upwards [P.trueDesignUniformPrefixEnvelope_bounded (k:=k) hbound lo hi] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (P.trueDesignUniformPrefixEnvelope_nonnegative lo hi q)]
    exact hq
  have h := ProphetSecretary.Probability.countableConditionalMaximum_bounded μ ℱ E
    ProphetSecretary.Probability.rationalObservationTime (Nat.cast_nonneg n) hb
  exact h.mono fun q hq => mul_le_mul_of_nonneg_left hq (by norm_num)

/-- Paper `upstat:suffix`: the pure localized all-future second moment. -/
theorem Instance.trueDesignFutureError_secondMoment_localized (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo hi u a : ℝ}
    (hlo : 0≤lo) (hlohi : lo≤hi) (hhi : 0<hi) (hu0 : 0≤u) (hu1 : u≤1)
    (hValue : optimalScalarValue P 1 (hi*u)≤a) :
    Integrable (fun q => P.trueDesignFutureError k (lo*u) (hi*u) q^2)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ q,P.trueDesignFutureError k (lo*u) (hi*u) q^2 ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤
      (16*(18*(8+4*(hi-lo)^2/hi)))*a/(k:ℝ) := by
  have h := P.trueDesignCountableFutureError_secondMoment (k:=k) hbound (lo*u) (hi*u) ProphetSecretary.Probability.rationalObservationTime
  refine ⟨h.1,?_⟩
  have he := P.trueDesignUniformPrefixEnvelope_two_localized (k:=k) hbound hlo hlohi hhi hu0 hu1 hValue
  exact h.2.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤16)).trans_eq (by ring))

noncomputable def Instance.trueDesignRestartedFutureError (P : Instance n) (k : ℕ) [NeZero k]
    (lo hi t : ℝ) (u : Fin n → ℝ) (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : ℝ :=
  (P.restrictTo (ProphetSecretary.Probability.pendingClockSet t u)).trueDesignFutureError k (lo*(1-t)) (hi*(1-t))
    (normalizedRefreshedStateCoordinates t u q)

lemma Instance.measurable_trueDesignRestartedFutureError (P : Instance n) (lo hi : ℝ)
    {t : ℝ} (ht : t<1) (u : Fin n → ℝ) : Measurable (P.trueDesignRestartedFutureError k lo hi t u) :=
  ((P.restrictTo (ProphetSecretary.Probability.pendingClockSet t u)).measurable_trueDesignFutureError _ _).comp
    (P.normalizedRefreshedStateCoordinates_measurePreserving ht u).measurable

theorem Instance.trueDesignRestartedFutureError_secondMoment (P : Instance n)
    (hbound : ∀ i,∀ᵐ x ∂P.law i,x≤1) {lo hi t a : ℝ}
    (hlo : 0≤lo) (hlohi : lo≤hi) (hhi : 0<hi) (ht0 : 0≤t) (ht1 : t<1)
    (u : Fin n → ℝ)
    (hValue : P.continuationValue (ProphetSecretary.Probability.pendingClockSet t u) (1-t) 1 hi≤a) :
    Integrable (fun q => P.trueDesignRestartedFutureError k lo hi t u q^2)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ q,P.trueDesignRestartedFutureError k lo hi t u q^2 ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))≤
      (16*(18*(8+4*(hi-lo)^2/hi)))*a/(k:ℝ) := by
  let A := ProphetSecretary.Probability.pendingClockSet t u
  have hA : ∀ j,∀ᵐ x ∂(P.restrictTo A).law j,x≤1 := fun j => hbound (stateEmbedding A j)
  have hm := (P.restrictTo A).trueDesignFutureError_secondMoment_localized (k:=k) hA hlo hlohi hhi
    (sub_nonneg.mpr ht1.le) (by linarith : 1-t≤1) hValue
  have hp := P.normalizedRefreshedStateCoordinates_measurePreserving (k:=k) ht1 u
  have he := hp.hasLaw.integral_comp (((P.restrictTo A).measurable_trueDesignFutureError (lo*(1-t)) (hi*(1-t))).pow_const 2).aestronglyMeasurable
  exact ⟨hp.integrable_comp_of_integrable hm.1,he.trans_le hm.2⟩

end ProphetSecretary.Model
