import ProphetSecretary.Statistics.TrueDesignFutureError
import ProphetSecretary.Statistics.EntranceFutureMoments

/-!
# True-design error after a clock-history entrance

The training data remain independent when pending clocks are refreshed. The
conditional reset identity gives the pure second moment at deterministic
prefixes. Disjoint grid entrance events and weighted Fatou transfer it to the
actual clock-only critical entrance, including its post-arrival state.
-/

open MeasureTheory Set Filter
open scoped Classical Topology BigOperators

namespace ProphetSecretary.Model

set_option maxHeartbeats 1200000

variable {n k : ℕ} [NeZero k]

noncomputable def Instance.trueDesignStateFutureError (P : Instance n) (k : ℕ) [NeZero k]
    (lo hi t : ℝ) (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : ℝ :=
  ∑ A : Finset (Fin n), if ProphetSecretary.Probability.pendingClockSet t q.2 = A then
    (P.restrictTo A).trueDesignFutureError k (lo*(1-t)) (hi*(1-t)) (stateTrainingFutureCoordinates A t q) else 0

lemma Instance.trueDesignStateFutureError_eq (P : Instance n) (lo hi t : ℝ)
    (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) :
    P.trueDesignStateFutureError k lo hi t q =
      (P.restrictTo (ProphetSecretary.Probability.pendingClockSet t q.2)).trueDesignFutureError k
        (lo*(1-t)) (hi*(1-t))
        (stateTrainingFutureCoordinates (ProphetSecretary.Probability.pendingClockSet t q.2) t q) := by
  unfold trueDesignStateFutureError
  rw [Finset.sum_eq_single (ProphetSecretary.Probability.pendingClockSet t q.2)]
  · exact if_pos rfl
  · intro A _ hA
    exact if_neg (Ne.symm hA)
  · simp

lemma Instance.measurable_trueDesignStateFutureError (P : Instance n) (lo hi t : ℝ) :
    Measurable (P.trueDesignStateFutureError k lo hi t) := by
  apply Finset.measurable_sum
  intro A _
  apply Measurable.ite
    (measurableSet_eq_fun ((ProphetSecretary.Probability.measurable_pendingClockSet t).comp measurable_snd) measurable_const)
  · exact ((P.restrictTo A).measurable_trueDesignFutureError _ _).comp (measurable_stateTrainingFutureCoordinates A t)
  · exact measurable_const

lemma Instance.trueDesignStateFutureError_nonnegative (P : Instance n) (lo hi t : ℝ)
    (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : 0 ≤ P.trueDesignStateFutureError k lo hi t q := by
  rw [P.trueDesignStateFutureError_eq]
  exact (P.restrictTo _).trueDesignFutureError_nonnegative _ _ _

/-- The reset is an identity of actual functions, rather than an independence
assumption imposed on a random entrance state. -/
lemma Instance.trueDesignStateFutureError_restart (P : Instance n) (lo hi : ℝ) {t : ℝ} (ht : t < 1)
    (q r : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) (hr : ∀ i, 0 ≤ r.2 i) :
    P.trueDesignStateFutureError k lo hi t (ProphetSecretary.Probability.restartTrainingClocks t (q,r)) =
      P.trueDesignRestartedFutureError k lo hi t q.2 r := by
  rw [P.trueDesignStateFutureError_eq]
  have hA := ProphetSecretary.Probability.pendingClockSet_refresh ht.le q.2 r.2 hr
  have hA' : ProphetSecretary.Probability.pendingClockSet t
      (ProphetSecretary.Probability.restartTrainingClocks t (q,r)).2 =
      ProphetSecretary.Probability.pendingClockSet t q.2 := hA
  have he := congrArg (fun A => (P.restrictTo A).trueDesignFutureError k (lo*(1-t)) (hi*(1-t))
    (stateTrainingFutureCoordinates A t (ProphetSecretary.Probability.restartTrainingClocks t (q,r)))) hA'
  exact he.trans rfl

lemma Instance.trueDesignRestartedFutureError_bounded (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (lo hi : ℝ) {t : ℝ} (ht : t < 1) (u : Fin n → ℝ) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      P.trueDesignRestartedFutureError k lo hi t u q ≤ 2 * (n : ℝ) := by
  let A := ProphetSecretary.Probability.pendingClockSet t u
  have hA : ∀ j, ∀ᵐ x ∂(P.restrictTo A).law j, x ≤ 1 := fun j => hbound (stateEmbedding A j)
  have hp := P.normalizedRefreshedStateCoordinates_measurePreserving (k := k) ht u
  have hb := hp.quasiMeasurePreserving.ae ((P.restrictTo A).trueDesignFutureError_bounded (k := k) hA
    (lo*(1-t)) (hi*(1-t)))
  have hcard : (A.card : ℝ) ≤ n := by
    have hn : A.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
    exact_mod_cast hn
  exact hb.mono fun q hq => hq.trans (by nlinarith only [hcard])

lemma Instance.trueDesignStateFutureError_bounded (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (lo hi : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      P.trueDesignStateFutureError k lo hi t q ≤ 2 * (n : ℝ) := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  have hp := ProphetSecretary.Probability.restartTrainingClocks_measurePreserving (n := n)
    (P.trainingCoordinateLaw k) ht0 ht1
  have hs : MeasurableSet {q | P.trueDesignStateFutureError k lo hi t q ≤ 2*(n : ℝ)} :=
    measurableSet_le (P.measurable_trueDesignStateFutureError lo hi t) measurable_const
  have hprod : ∀ᵐ qr ∂μ.prod μ,
      P.trueDesignStateFutureError k lo hi t (ProphetSecretary.Probability.restartTrainingClocks t qr) ≤ 2*(n : ℝ) := by
    apply (Measure.ae_prod_iff_ae_ae (hp.measurable hs)).mpr
    exact Eventually.of_forall fun q => by
      have hv : ∀ᵐ r ∂μ, ∀ i, 0 ≤ r.2 i :=
        (measurePreserving_snd (μ := P.trainingCoordinateLaw k) (ν := Instance.clocksLaw n)).quasiMeasurePreserving.ae
          ((Instance.clocks_mem_unitInterval (n := n)).mono fun _ h => fun i => (h i).1)
      filter_upwards [hv, P.trueDesignRestartedFutureError_bounded (k := k) hbound lo hi ht1 q.2] with r hr hb
      rw [P.trueDesignStateFutureError_restart lo hi ht1 q r hr]
      exact hb
  have he := ae_map_iff (μ := μ.prod μ) hp.measurable.aemeasurable hs
  have hmap : Measure.map (ProphetSecretary.Probability.restartTrainingClocks t) (μ.prod μ) = μ := hp.map_eq
  rw [hmap] at he
  exact he.mpr hprod

lemma Instance.integrable_trueDesignStateFutureError_pow (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (lo hi : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (p : ℕ) :
    Integrable (fun q => P.trueDesignStateFutureError k lo hi t q ^ p)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) := by
  apply Integrable.of_bound ((P.measurable_trueDesignStateFutureError lo hi t).pow_const p).aestronglyMeasurable ((2*(n : ℝ))^p)
  filter_upwards [P.trueDesignStateFutureError_bounded (k := k) hbound lo hi ht0 ht1] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (P.trueDesignStateFutureError_nonnegative lo hi t q) p)]
  exact pow_le_pow_left₀ (P.trueDesignStateFutureError_nonnegative lo hi t q) hq p

theorem Instance.trueDesignStateFutureError_transfer (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {lo hi t₀ : ℝ} (hlo : 0 ≤ lo) (ht₀ : t₀ < 1)
    (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) (A : Finset (Fin n))
    (hA : ProphetSecretary.Probability.pendingClockSet t₀ q.2 = A)
    (hdom : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ Icc (lo*(1-t₀)) (hi*(1-t₀)),
      let qA := stateTrainingFutureCoordinates A t₀ q
      |(totalEmpiricalInstance (reservoirCoordinates.symm qA.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet s qA.2) (1-s) 1 ζ -
        (P.restrictTo A).continuationValue (ProphetSecretary.Probability.pendingClockSet s qA.2) (1-s) 1 ζ| ≤
        (P.restrictTo A).trueDesignFutureError k (lo*(1-t₀)) (hi*(1-t₀)) qA) :
    ∀ t ∈ Icc t₀ 1, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
        P.trueDesignStateFutureError k lo hi t₀ q := by
  subst A
  let Q := totalEmpiricalInstance (reservoirCoordinates.symm q.1)
  have hQ := totalEmpiricalInstance_integrable (reservoirCoordinates.symm q.1)
  intro t ht z hz
  let s := (t-t₀)/(1-t₀)
  have hd : 0 < 1-t₀ := sub_pos.mpr ht₀
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
    (div_le_one hd).mpr (by linarith only [ht.2])⟩
  have hζ : z*(1-t₀) ∈ Icc (lo*(1-t₀)) (hi*(1-t₀)) :=
    ⟨mul_le_mul_of_nonneg_right hz.1 hd.le,mul_le_mul_of_nonneg_right hz.2 hd.le⟩
  have hsub := hdom s hs (z*(1-t₀)) hζ
  have hz0 : 0 ≤ z := hlo.trans hz.1
  have hRQ := Q.pendingContinuationValue_rescale hQ hz0 ht₀ ht.1 ht.2 q.2
  have hRP := P.pendingContinuationValue_rescale hP hz0 ht₀ ht.1 ht.2 q.2
  change |(Q.restrictTo (ProphetSecretary.Probability.pendingClockSet t₀ q.2)).continuationValue
      (ProphetSecretary.Probability.pendingClockSet s (ProphetSecretary.Probability.normalizedStateClocks t₀ q.2))
      (1-s) 1 (z*(1-t₀)) -
    (P.restrictTo (ProphetSecretary.Probability.pendingClockSet t₀ q.2)).continuationValue
      (ProphetSecretary.Probability.pendingClockSet s (ProphetSecretary.Probability.normalizedStateClocks t₀ q.2))
      (1-s) 1 (z*(1-t₀))| ≤ _ at hsub
  rw [hRQ,hRP] at hsub
  rw [P.trueDesignStateFutureError_eq]
  exact hsub

theorem Instance.trueDesignStateFutureError_fixedLater_dominates (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi t₀ t z : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ < 1)
    (ht : t ∈ Icc t₀ 1) (hz : z ∈ Icc lo hi) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignStateFutureError k lo hi t₀ q := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let G : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ := fun q =>
    |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
        (ProphetSecretary.Probability.pendingClockSet t q.2) (max 0 (1-t)) 1 z -
      P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (max 0 (1-t)) 1 z|
  have hP := P.integrable_maximum_of_bounded hbound
  have hz0 : 0 ≤ z := hlo.trans hz.1
  have hMP := ProphetSecretary.Probability.restartTrainingClocks_measurePreserving (n := n)
    (P.trainingCoordinateLaw k) ht₀0 ht₀1
  have hSet : MeasurableSet {q | G q ≤ P.trueDesignStateFutureError k lo hi t₀ q} :=
    measurableSet_le (P.measurable_pendingValueError t z hz0) (P.measurable_trueDesignStateFutureError lo hi t₀)
  have hprod : ∀ᵐ qr ∂μ.prod μ,
      G (ProphetSecretary.Probability.restartTrainingClocks t₀ qr) ≤
        P.trueDesignStateFutureError k lo hi t₀ (ProphetSecretary.Probability.restartTrainingClocks t₀ qr) := by
    apply (Measure.ae_prod_iff_ae_ae (hMP.measurable hSet)).mpr
    exact Eventually.of_forall fun q => by
      let A := ProphetSecretary.Probability.pendingClockSet t₀ q.2
      have hA : ∀ j, ∀ᵐ x ∂(P.restrictTo A).law j, x ≤ 1 := fun j => hbound (stateEmbedding A j)
      have hp := P.normalizedRefreshedStateCoordinates_measurePreserving (k := k) ht₀1 q.2
      have hdom := hp.quasiMeasurePreserving.ae
        ((P.restrictTo A).trueDesignFutureError_dominates (k := k) hA
          (mul_nonneg hlo (sub_nonneg.mpr ht₀1.le))
          (mul_le_mul_of_nonneg_right hlohi (sub_nonneg.mpr ht₀1.le)))
      have hv : ∀ᵐ r ∂μ, ∀ i, 0 ≤ r.2 i :=
        (measurePreserving_snd (μ := P.trainingCoordinateLaw k) (ν := Instance.clocksLaw n)).quasiMeasurePreserving.ae
          ((Instance.clocks_mem_unitInterval (n := n)).mono fun _ h => fun i => (h i).1)
      filter_upwards [hdom,hv] with r hr hrv
      let q' := ProphetSecretary.Probability.restartTrainingClocks t₀ (q,r)
      have hA' : ProphetSecretary.Probability.pendingClockSet t₀ q'.2 = A :=
        ProphetSecretary.Probability.pendingClockSet_refresh ht₀1.le q.2 r.2 hrv
      have htransfer := P.trueDesignStateFutureError_transfer hP hlo ht₀1 q' A hA' hr
      have h := htransfer t ht z hz
      change G q' ≤ _
      simpa only [G,max_eq_right (sub_nonneg.mpr ht.2)] using h
  have he := ae_map_iff (μ := μ.prod μ) hMP.measurable.aemeasurable hSet
  have hmap : Measure.map (ProphetSecretary.Probability.restartTrainingClocks t₀) (μ.prod μ) = μ := hMP.map_eq
  rw [hmap] at he
  have hmain := he.mpr hprod
  exact hmain.mono fun q hq => by
    simpa only [G,max_eq_right (sub_nonneg.mpr ht.2)] using hq

theorem Instance.trueDesignStateFutureError_dominates_later (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi t₀ : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ < 1) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      ∀ t ∈ Icc t₀ 1, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignStateFutureError k lo hi t₀ q := by
  let T : ℕ → ℝ := fun j => t₀+(1-t₀)*ProphetSecretary.Probability.rationalObservationTime j
  let Z : ℕ → ℝ := fun l => lo+(hi-lo)*ProphetSecretary.Probability.rationalObservationTime l
  have hT (j : ℕ) : T j ∈ Icc t₀ 1 := by
    have hj := ProphetSecretary.Probability.rationalObservationTime_mem j
    have hnn := mul_nonneg (sub_nonneg.mpr ht₀1.le) hj.1
    have hup := mul_le_mul_of_nonneg_left hj.2.le (sub_nonneg.mpr ht₀1.le)
    dsimp [T]
    constructor <;> nlinarith only [hnn,hup]
  have hZ (l : ℕ) : Z l ∈ Icc lo hi := by
    have hl := ProphetSecretary.Probability.rationalObservationTime_mem l
    have hnn := mul_nonneg (sub_nonneg.mpr hlohi) hl.1
    have hup := mul_le_mul_of_nonneg_left hl.2.le (sub_nonneg.mpr hlohi)
    dsimp [Z]
    constructor <;> nlinarith only [hnn,hup]
  have hgrid : ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n), ∀ j l,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet (T j) q.2) (max 0 (1-T j)) 1 (Z l) -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet (T j) q.2) (max 0 (1-T j)) 1 (Z l)| ≤
      P.trueDesignStateFutureError k lo hi t₀ q := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro l
    have h := P.trueDesignStateFutureError_fixedLater_dominates (k := k) hbound hlo hlohi ht₀0 ht₀1 (hT j) (hZ l)
    simpa only [max_eq_right (sub_nonneg.mpr (hT j).2)] using h
  have hP := P.integrable_maximum_of_bounded hbound
  filter_upwards [hgrid] with q hq
  let Q := totalEmpiricalInstance (reservoirCoordinates.symm q.1)
  have hQ := totalEmpiricalInstance_integrable (reservoirCoordinates.symm q.1)
  have hAll := pendingValueError_extend_unitGrid Q P hQ hP hlo hlohi ht₀1 q.2 hq
  intro t ht z hz
  have h := hAll t ht z hz
  simpa only [max_eq_right (sub_nonneg.mpr ht.2)] using h

lemma Instance.trueDesignStateFutureError_condExp_moment_transfer (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi t a K : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (p : ℕ)
    (hkernel : ∀ u : Fin n → ℝ,
      P.continuationValue (ProphetSecretary.Probability.pendingClockSet t u) (1-t) 1 hi ≤ a →
      (∫ r, P.trueDesignRestartedFutureError k lo hi t u r ^ p
        ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤ K) :
    let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
    ∀ᵐ q ∂μ,
      P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 hi ≤ a →
      μ[(fun r => P.trueDesignStateFutureError k lo hi t r ^ p) |
        ProphetSecretary.Probability.observedClockSigma ((Fin n × Fin k) → ℝ) n t] q ≤ K := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  have hf := P.integrable_trueDesignStateFutureError_pow (k := k) hbound lo hi ht0 ht1 p
  have hCE := ProphetSecretary.Probability.condExp_observedClockHistory (n := n)
    (P.trainingCoordinateLaw k) ht0 ht1 ((P.measurable_trueDesignStateFutureError lo hi t).pow_const p) hf
  filter_upwards [hCE] with q hq
  intro hValue
  have hv : ∀ᵐ r ∂μ, ∀ i, 0 ≤ r.2 i :=
    (measurePreserving_snd (μ := P.trainingCoordinateLaw k) (ν := Instance.clocksLaw n)).quasiMeasurePreserving.ae
      ((Instance.clocks_mem_unitInterval (n := n)).mono fun _ h => fun i => (h i).1)
  have hEq : (∫ r, P.trueDesignStateFutureError k lo hi t
      (ProphetSecretary.Probability.restartTrainingClocks t (q,r)) ^ p ∂μ) =
      ∫ r, P.trueDesignRestartedFutureError k lo hi t q.2 r ^ p ∂μ := by
    apply integral_congr_ae
    exact hv.mono fun r hr => congrArg (fun x : ℝ => x^p) (P.trueDesignStateFutureError_restart lo hi ht1 q r hr)
  rw [hq, hEq]
  exact hkernel q.2 hValue

/-- The explicit second conditional moment used by finite-grid entrances. -/
theorem Instance.trueDesignStateFutureError_condExp_secondMoment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi t a : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
    ∀ᵐ q ∂μ,
      P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 hi ≤ a →
      μ[(fun r => P.trueDesignStateFutureError k lo hi t r ^ 2) |
        ProphetSecretary.Probability.observedClockSigma ((Fin n × Fin k) → ℝ) n t] q ≤
      (16 * (18 * (8 + 4 * (hi-lo)^2 / hi))) * (a / (k : ℝ)) := by
  apply P.trueDesignStateFutureError_condExp_moment_transfer hbound ht0 ht1 2
  intro u hValue
  simpa only [mul_div_assoc] using
    (P.trueDesignRestartedFutureError_secondMoment (k := k) hbound hlo hlohi hhi ht0 ht1 u hValue).2

noncomputable def trueDesignRestartMomentBound (k : ℕ) (lo hi a : ℝ) (_p : ℕ) : ℝ :=
  (16 * (18 * (8 + 4 * (hi-lo)^2 / hi))) * (a / (k : ℝ))

lemma trueDesignRestartMomentBound_nonnegative (k : ℕ) {lo hi a : ℝ}
    (hhi : 0 < hi) (ha : 0 ≤ a) (p : ℕ) : 0 ≤ trueDesignRestartMomentBound k lo hi a p := by
  dsimp [trueDesignRestartMomentBound]; positivity

lemma Instance.trueDesignStateFutureError_condExp_moment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi t a : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi) (ht0 : 0 ≤ t) (ht1 : t < 1)
    {p : ℕ} (hp : p=2) :
    let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
    ∀ᵐ q ∂μ,
      P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 hi ≤ a →
      μ[(fun r => P.trueDesignStateFutureError k lo hi t r ^ p) |
        ProphetSecretary.Probability.observedClockSigma ((Fin n × Fin k) → ℝ) n t] q ≤
      trueDesignRestartMomentBound k lo hi a p := by
  subst p
  exact P.trueDesignStateFutureError_condExp_secondMoment hbound hlo hlohi hhi ht0 ht1

/-- The random multiplier observes only elapsed clocks, and its support lies in
the actual true-law critical region. No training-selected centering is used. -/
theorem Instance.weighted_critical_trueDesignStateFutureError_moment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi t a D : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi) (ht0 : 0 ≤ t) (ht1 : t < 1)
    {p : ℕ} (hp : p=2)
    (H : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ)
    (hH : StronglyMeasurable[ProphetSecretary.Probability.observedClockSigma ((Fin n × Fin k) → ℝ) n t] H)
    (hD : 0 ≤ D)
    (hHb : ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n), 0 ≤ H q ∧ H q ≤ D)
    (hcritical : ∀ q, H q ≠ 0 →
      P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 hi ≤ a) :
    (∫ q, H q * P.trueDesignStateFutureError k lo hi t q ^ p
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p * ∫ q, H q
        ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n) := by
  have hC := P.trueDesignStateFutureError_condExp_moment (k := k) (a := a) hbound hlo hlohi hhi ht0 ht1 hp
  apply ProphetSecretary.Probability.integral_weighted_condExp_bound
    ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n))
    (ProphetSecretary.Probability.observedClockSigma_le t) hH
    (P.integrable_trueDesignStateFutureError_pow hbound lo hi ht0 ht1 p) hD hHb
  exact hC.mono fun q hq hne => hq (hcritical q hne)

theorem Instance.trueDesignGridEntrance_weighted_moment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (j : ℕ) (ht0 : 0 ≤ τ j) (ht1 : τ j < 1)
    {p : ℕ} (hp : p=2) :
    (∫ q, P.gridEntranceSizeMultiplier τ hi a j q * P.trueDesignStateFutureError k lo hi (τ j) q ^ p
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p * ∫ q, P.gridEntranceSizeMultiplier τ hi a j q
        ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n) := by
  apply P.weighted_critical_trueDesignStateFutureError_moment hbound hlo hlohi hhi ht0 ht1 hp
    (P.gridEntranceSizeMultiplier τ hi a j) (P.stronglyMeasurable_gridEntranceSizeMultiplier τ hτ hi a j)
    (by linarith [P.totalFirstMoment_nonnegative] : 0 ≤ P.totalFirstMoment+1)
    (Eventually.of_forall fun q => P.gridEntranceSizeMultiplier_mem τ hi a j ht0 ht1.le q)
  intro q hne
  by_cases he : P.firstCriticalGridEvent τ hi a j q.2
  · exact he.1
  · exact False.elim (hne (if_neg he))

lemma Instance.integrable_trueDesignGridEntrance_weightedError (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (τ : ℕ → ℝ) (hτ : Monotone τ)
    (lo hi a : ℝ) (j : ℕ) (ht0 : 0 ≤ τ j) (ht1 : τ j < 1) (p : ℕ) :
    Integrable (fun q => P.gridEntranceSizeMultiplier (k := k) τ hi a j q * P.trueDesignStateFutureError k lo hi (τ j) q ^ p)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) := by
  have hHm := (P.stronglyMeasurable_gridEntranceSizeMultiplier (k := k) τ hτ hi a j).mono
    (ProphetSecretary.Probability.observedClockSigma_le (τ j))
  have hm : AEStronglyMeasurable (fun q => P.gridEntranceSizeMultiplier (k := k) τ hi a j q *
      P.trueDesignStateFutureError k lo hi (τ j) q ^ p) ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) :=
    hHm.aestronglyMeasurable.mul ((P.measurable_trueDesignStateFutureError lo hi (τ j)).pow_const p).aestronglyMeasurable
  apply Integrable.of_bound hm ((P.totalFirstMoment+1)*(2*(n : ℝ))^p)
  filter_upwards [P.trueDesignStateFutureError_bounded (k := k) hbound lo hi ht0 ht1] with q hq
  have hH := P.gridEntranceSizeMultiplier_mem (k := k) τ hi a j ht0 ht1.le q
  have hE := P.trueDesignStateFutureError_nonnegative (k := k) lo hi (τ j) q
  change ‖P.gridEntranceSizeMultiplier τ hi a j q * P.trueDesignStateFutureError k lo hi (τ j) q ^ p‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hH.1 (pow_nonneg hE p))]
  exact mul_le_mul hH.2 (pow_le_pow_left₀ hE hq p) (pow_nonneg hE p)
    (by linarith [P.totalFirstMoment_nonnegative])

/-- Discrete-grid weighted moments underlying the entrance argument, with no
factor depending on the grid cardinality. -/
theorem Instance.integral_trueDesignGridEntrance_weightedError_sum_le (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi) (ha : 0 ≤ a)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ) (hTimes : ∀ j < N, τ j ∈ Ico (0 : ℝ) 1)
    {p : ℕ} (hp : p=2) :
    (∫ q, ∑ j ∈ Finset.range N, P.gridEntranceSizeMultiplier (k := k) τ hi a j q * P.trueDesignStateFutureError k lo hi (τ j) q ^ p
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p * (a*(1+P.totalFirstMoment)/hi) := by
  have hP := P.integrable_maximum_of_bounded hbound
  have hI (j : ℕ) (hj : j ∈ Finset.range N) := P.integrable_trueDesignGridEntrance_weightedError (k := k)
    hbound τ hτ lo hi a j (hTimes j (Finset.mem_range.mp hj)).1 (hTimes j (Finset.mem_range.mp hj)).2 p
  rw [integral_finsetSum _ hI]
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun j hj =>
    P.trueDesignGridEntrance_weighted_moment (k := k) (a := a) hbound hlo hlohi hhi τ hτ j
      (hTimes j (Finset.mem_range.mp hj)).1 (hTimes j (Finset.mem_range.mp hj)).2 hp)
  apply hsum.trans
  rw [← Finset.mul_sum]
  have hH (j : ℕ) (hj : j ∈ Finset.range N) := P.gridEntranceSizeMultiplier_integrable (k := k) τ hτ hi a j
    (hTimes j (Finset.mem_range.mp hj)).1 (hTimes j (Finset.mem_range.mp hj)).2.le
  rw [← integral_finsetSum _ hH]
  exact mul_le_mul_of_nonneg_left
    (P.integral_gridEntranceSize_sum_le (k := k) hP τ hτ hhi ha N
      (fun j hj => ⟨(hTimes j hj).1,(hTimes j hj).2.le⟩))
    (trueDesignRestartMomentBound_nonnegative k hhi ha p)

noncomputable def Instance.trueDesignGridEntranceError (P : Instance n) (k : ℕ) [NeZero k]
    (τ : ℕ → ℝ) (lo hi a : ℝ) (N : ℕ) (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : ℝ :=
  ∑ j ∈ Finset.range N, if P.firstCriticalGridEvent τ hi a j q.2 then P.trueDesignStateFutureError k lo hi (τ j) q else 0

lemma Instance.trueDesignGridEntrance_size_error_identity (P : Instance n) (τ : ℕ → ℝ) (lo hi a : ℝ)
    (N p : ℕ) (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) :
    P.gridEntranceSize k τ hi a N q * P.trueDesignGridEntranceError k τ lo hi a N q ^ p =
      ∑ j ∈ Finset.range N, P.gridEntranceSizeMultiplier τ hi a j q * P.trueDesignStateFutureError k lo hi (τ j) q ^ p := by
  exact ProphetSecretary.Statistics.product_sums_one_active (Finset.range N)
    (fun j => P.firstCriticalGridEvent τ hi a j q.2)
    (fun i _ j _ hEi hEj => P.firstCriticalGridEvent_unique τ hi a q.2 hEi hEj)
    (fun j => P.remainingSize (τ j) q.2) (fun j => P.trueDesignStateFutureError k lo hi (τ j) q) p

/-- A genuine random finite-grid entrance has the desired weighted moments. -/
theorem Instance.trueDesignGridEntrance_weightedError_moment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi) (ha : 0 ≤ a)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ) (hTimes : ∀ j < N, τ j ∈ Ico (0 : ℝ) 1)
    {p : ℕ} (hp : p=2) :
    Integrable (fun q => P.gridEntranceSize k τ hi a N q * P.trueDesignGridEntranceError k τ lo hi a N q ^ p)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ q, P.gridEntranceSize k τ hi a N q * P.trueDesignGridEntranceError k τ lo hi a N q ^ p
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p * (a*(1+P.totalFirstMoment)/hi) := by
  have hI : Integrable (fun q => ∑ j ∈ Finset.range N,
      P.gridEntranceSizeMultiplier τ hi a j q * P.trueDesignStateFutureError k lo hi (τ j) q ^ p)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) :=
    integrable_finsetSum _ fun j hj => P.integrable_trueDesignGridEntrance_weightedError (k := k) hbound τ hτ lo hi a j
      (hTimes j (Finset.mem_range.mp hj)).1 (hTimes j (Finset.mem_range.mp hj)).2 p
  have heq : (fun q => P.gridEntranceSize k τ hi a N q * P.trueDesignGridEntranceError k τ lo hi a N q ^ p) =
      (fun q => ∑ j ∈ Finset.range N, P.gridEntranceSizeMultiplier τ hi a j q * P.trueDesignStateFutureError k lo hi (τ j) q ^ p) :=
    funext fun q => P.trueDesignGridEntrance_size_error_identity τ lo hi a N p q
  rw [heq]
  exact ⟨hI,P.integral_trueDesignGridEntrance_weightedError_sum_le hbound hlo hlohi hhi ha τ hτ N hTimes hp⟩

lemma Instance.trueDesignGridEntranceError_eq_of_event (P : Instance n) (τ : ℕ → ℝ) (lo hi a : ℝ)
    {j N : ℕ} (hj : j<N) (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)))
    (hE : P.firstCriticalGridEvent τ hi a j q.2) :
    P.trueDesignGridEntranceError k τ lo hi a N q = P.trueDesignStateFutureError k lo hi (τ j) q := by
  unfold trueDesignGridEntranceError
  rw [Finset.sum_eq_single j]
  · exact if_pos hE
  · intro l _ hlj
    exact if_neg (fun hl => hlj (P.firstCriticalGridEvent_unique τ hi a q.2 hl hE))
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr hj))

lemma Instance.trueDesignGridEntranceError_nonnegative (P : Instance n) (τ : ℕ → ℝ) (lo hi a : ℝ)
    (N : ℕ) (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : 0 ≤ P.trueDesignGridEntranceError k τ lo hi a N q := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact P.trueDesignStateFutureError_nonnegative lo hi (τ j) q
  · exact le_rfl

lemma Instance.measurable_trueDesignGridEntranceError (P : Instance n) (τ : ℕ → ℝ) (hτ : Monotone τ)
    (lo hi a : ℝ) (N : ℕ) : Measurable (P.trueDesignGridEntranceError k τ lo hi a N) := by
  apply Finset.measurable_sum
  intro j _
  have hE := P.measurableSet_firstCriticalGridEvent (k := k) τ hτ hi a j
  have hm := ProphetSecretary.Probability.observedClockSigma_le (D := (Fin n × Fin k) → ℝ) (n := n) (τ j)
  exact Measurable.ite (hm _ hE) (P.measurable_trueDesignStateFutureError lo hi (τ j)) measurable_const

lemma Instance.trueDesignGridEntranceError_bounded (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (τ : ℕ → ℝ) (lo hi a : ℝ) (N : ℕ)
    (hTimes : ∀ j<N, τ j ∈ Ico (0 : ℝ) 1) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n), P.trueDesignGridEntranceError k τ lo hi a N q ≤ 2*(n : ℝ) := by
  have hall : ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      ∀ j<N, P.trueDesignStateFutureError k lo hi (τ j) q ≤ 2*(n : ℝ) := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j<N
    · exact (P.trueDesignStateFutureError_bounded (k := k) hbound lo hi (hTimes j hj).1 (hTimes j hj).2).mono fun q hq _ => hq
    · exact Eventually.of_forall fun _ h => False.elim (hj h)
  filter_upwards [hall] with q hq
  by_cases hex : ∃ j<N, P.firstCriticalGridEvent τ hi a j q.2
  · obtain ⟨j,hj,hE⟩ := hex
    rw [P.trueDesignGridEntranceError_eq_of_event τ lo hi a hj q hE]
    exact hq j hj
  · have hz : P.trueDesignGridEntranceError k τ lo hi a N q = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact if_neg (fun hE => hex ⟨j,Finset.mem_range.mp hj,hE⟩)
    rw [hz]
    positivity

/-- All future times and scalar choices are controlled on the same event. -/
theorem Instance.trueDesignGridEntranceError_dominates_after_event (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (τ : ℕ → ℝ) (N : ℕ) (hTimes : ∀ j<N, τ j ∈ Ico (0 : ℝ) 1) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n), ∀ j<N,
      P.firstCriticalGridEvent τ hi a j q.2 → ∀ t ∈ Icc (τ j) 1, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignGridEntranceError k τ lo hi a N q := by
  have hall : ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n), ∀ j<N,
      ∀ t ∈ Icc (τ j) 1, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignStateFutureError k lo hi (τ j) q := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j<N
    · exact (P.trueDesignStateFutureError_dominates_later (k := k) hbound hlo hlohi (hTimes j hj).1 (hTimes j hj).2).mono
        fun q hq _ => hq
    · exact Eventually.of_forall fun _ h => False.elim (hj h)
  filter_upwards [hall] with q hq
  intro j hj hE t ht z hz
  rw [P.trueDesignGridEntranceError_eq_of_event τ lo hi a hj q hE]
  exact hq j hj t ht z hz

lemma Instance.trueDesignGridEntrance_eventMoment_le (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (j : ℕ) (ht0 : 0 ≤ τ j) (ht1 : τ j < 1)
    {p : ℕ} (hp : p=2) :
    (∫ q, if P.firstCriticalGridEvent τ hi a j q.2 then P.trueDesignStateFutureError k lo hi (τ j) q^p else 0
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p *
        ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)).real
          {q | P.firstCriticalGridEvent τ hi a j q.2} := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let E : Set (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) := {q | P.firstCriticalGridEvent τ hi a j q.2}
  let H := E.indicator (fun _ => (1 : ℝ))
  have hE := P.measurableSet_firstCriticalGridEvent (k := k) τ hτ hi a j
  have hm : StronglyMeasurable[ProphetSecretary.Probability.observedClockSigma ((Fin n × Fin k) → ℝ) n (τ j)] H :=
    (Measurable.ite hE measurable_const measurable_const).stronglyMeasurable
  have hb : ∀ᵐ q ∂μ, 0≤H q ∧ H q≤1 := Eventually.of_forall fun q => by
    simp only [H,Set.indicator_apply]
    split_ifs <;> norm_num
  have hM := P.weighted_critical_trueDesignStateFutureError_moment hbound hlo hlohi hhi ht0 ht1 hp H hm zero_le_one hb (by
    intro q hne
    by_cases hEq : P.firstCriticalGridEvent τ hi a j q.2
    · exact hEq.1
    · exact False.elim (hne (by simp only [H,E,Set.indicator_apply,Set.mem_setOf_eq,if_neg hEq])))
  have hEg : MeasurableSet E := (ProphetSecretary.Probability.observedClockSigma_le (n := n)
    (D := (Fin n × Fin k) → ℝ) (τ j)) _ hE
  have hHmean : (∫ q, H q ∂μ) = μ.real E := integral_indicator_one hEg
  have hfun : (fun q => H q * P.trueDesignStateFutureError k lo hi (τ j) q^p) =
      fun q => if P.firstCriticalGridEvent τ hi a j q.2 then P.trueDesignStateFutureError k lo hi (τ j) q^p else 0 := by
    funext q
    simp only [H,E,Set.indicator_apply,Set.mem_setOf_eq]
    split_ifs <;> simp
  rw [hfun,hHmean] at hM
  exact hM

theorem Instance.trueDesignGridEntranceError_moment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : 0 < hi) (ha : 0 ≤ a)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ) (hTimes : ∀ j<N, τ j∈Ico (0:ℝ) 1)
    {p : ℕ} (hp : p=2) :
    Integrable (fun q => P.trueDesignGridEntranceError k τ lo hi a N q^p)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ q, P.trueDesignGridEntranceError k τ lo hi a N q^p ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  have hp0 : 0<p := by subst p; omega
  have hI : Integrable (fun q => P.trueDesignGridEntranceError k τ lo hi a N q^p) μ := by
    apply Integrable.of_bound ((P.measurable_trueDesignGridEntranceError τ hτ lo hi a N).pow_const p).aestronglyMeasurable ((2*(n:ℝ))^p)
    filter_upwards [P.trueDesignGridEntranceError_bounded (k := k) hbound τ lo hi a N hTimes] with q hq
    change ‖P.trueDesignGridEntranceError k τ lo hi a N q^p‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (P.trueDesignGridEntranceError_nonnegative τ lo hi a N q) p)]
    exact pow_le_pow_left₀ (P.trueDesignGridEntranceError_nonnegative τ lo hi a N q) hq p
  refine ⟨hI,?_⟩
  have hfun : (fun q => P.trueDesignGridEntranceError k τ lo hi a N q^p) =
      (fun q => ∑ j∈Finset.range N, if P.firstCriticalGridEvent τ hi a j q.2 then P.trueDesignStateFutureError k lo hi (τ j) q^p else 0) := by
    funext q
    exact ProphetSecretary.Statistics.pow_sum_one_active (Finset.range N)
      (fun j => P.firstCriticalGridEvent τ hi a j q.2)
      (fun i _ j _ hEi hEj => P.firstCriticalGridEvent_unique τ hi a q.2 hEi hEj)
      (fun j => P.trueDesignStateFutureError k lo hi (τ j) q) hp0
  have hterms (j : ℕ) (hj : j∈Finset.range N) : Integrable
      (fun q => if P.firstCriticalGridEvent τ hi a j q.2 then P.trueDesignStateFutureError k lo hi (τ j) q^p else 0) μ :=
    (P.integrable_trueDesignStateFutureError_pow hbound lo hi (hTimes j (Finset.mem_range.mp hj)).1 (hTimes j (Finset.mem_range.mp hj)).2 p).indicator
      ((ProphetSecretary.Probability.observedClockSigma_le (n := n) (D := (Fin n × Fin k) → ℝ) (τ j)) _
        (P.measurableSet_firstCriticalGridEvent τ hτ hi a j))
  rw [hfun,integral_finsetSum _ hterms]
  have hsum := Finset.sum_le_sum (s:=Finset.range N) fun j hj =>
    P.trueDesignGridEntrance_eventMoment_le (k:=k) (a:=a) hbound hlo hlohi hhi τ hτ j
      (hTimes j (Finset.mem_range.mp hj)).1 (hTimes j (Finset.mem_range.mp hj)).2 hp
  apply hsum.trans
  rw [← Finset.mul_sum]
  have hK := trueDesignRestartMomentBound_nonnegative k (lo:=lo) hhi ha p
  have hb := mul_le_mul_of_nonneg_left (P.gridEntrance_eventProbability_sum_le (k:=k) τ hτ hi a N) hK
  simpa only [mul_one] using hb

noncomputable def Instance.trueDesignEntranceFutureError (P : Instance n) (k : ℕ) [NeZero k]
    (lo hi a : ℝ) : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ :=
  ProphetSecretary.Probability.lowerLimitEnvelope (fun m =>
    P.trueDesignGridEntranceError k (ProphetSecretary.Statistics.dyadicEntranceGrid m) lo hi a (2^m))

lemma Instance.measurable_trueDesignEntranceFutureError (P : Instance n) (lo hi a : ℝ) :
    Measurable (P.trueDesignEntranceFutureError k lo hi a) :=
  ProphetSecretary.Probability.measurable_lowerLimitEnvelope (fun m =>
    P.measurable_trueDesignGridEntranceError _ (ProphetSecretary.Statistics.dyadicEntranceGrid_monotone m) lo hi a _)

lemma Instance.trueDesignEntranceFutureError_nonnegative (P : Instance n) (lo hi a : ℝ)
    (q : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ))) : 0 ≤ P.trueDesignEntranceFutureError k lo hi a q :=
  ProphetSecretary.Probability.lowerLimitEnvelope_nonnegative _ _

lemma Instance.trueDesignEntranceFutureError_bounded (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (lo hi a : ℝ) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n), P.trueDesignEntranceFutureError k lo hi a q ≤ 2*(n:ℝ) := by
  have hb : ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      ∀ m, P.trueDesignGridEntranceError k (ProphetSecretary.Statistics.dyadicEntranceGrid m) lo hi a (2^m) q ≤ 2*(n:ℝ) :=
    ae_all_iff.mpr fun m => P.trueDesignGridEntranceError_bounded hbound _ lo hi a _
      (fun j _ => ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j)
  exact hb.mono fun q hq => ProphetSecretary.Probability.lowerLimitEnvelope_le _ q (by positivity) hq

/-- Common all-weight domination strictly after the actual critical entrance. -/
theorem Instance.trueDesignEntranceFutureError_dominates_later (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ} (hlo : 0 ≤ lo) (hlohi : lo≤hi) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      ∀ t ∈ Ioc (P.trueCriticalEntrance hi a q.2) 1, ∀ z ∈ Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignEntranceFutureError k lo hi a q := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  have hP := P.integrable_maximum_of_bounded hbound
  have hDom : ∀ᵐ q ∂μ, ∀ m, ∀ j<2^m,
      P.firstCriticalGridEvent (ProphetSecretary.Statistics.dyadicEntranceGrid m) hi a j q.2 →
      ∀ t∈Icc (ProphetSecretary.Statistics.dyadicEntranceGrid m j) 1, ∀ z∈Icc lo hi,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignGridEntranceError k (ProphetSecretary.Statistics.dyadicEntranceGrid m) lo hi a (2^m) q :=
    ae_all_iff.mpr fun m => P.trueDesignGridEntranceError_dominates_after_event hbound hlo hlohi _ _
      (fun j _ => ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j)
  have hBound : ∀ᵐ q ∂μ, ∀ m,
      P.trueDesignGridEntranceError k (ProphetSecretary.Statistics.dyadicEntranceGrid m) lo hi a (2^m) q ≤ 2*(n:ℝ) :=
    ae_all_iff.mpr fun m => P.trueDesignGridEntranceError_bounded hbound _ lo hi a _
      (fun j _ => ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j)
  filter_upwards [hDom,hBound] with q hq hqB
  intro t ht z hz
  have hlim := P.dyadic_gridEntranceTime_tendsto (a:=a) hP (hlo.trans hlohi) q.2
  have hNear : ∀ᶠ m in atTop,
      P.gridEntranceTime (ProphetSecretary.Statistics.dyadicEntranceGrid m) hi a (2^m) q.2 < t :=
    hlim.eventually (isOpen_Iio.mem_nhds ht.1)
  have hErr : ∀ᶠ m in atTop,
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (1-t) 1 z| ≤
      P.trueDesignGridEntranceError k (ProphetSecretary.Statistics.dyadicEntranceGrid m) lo hi a (2^m) q := by
    filter_upwards [hNear] with m hm
    by_cases hex : ∃ j<2^m, P.firstCriticalGridEvent (ProphetSecretary.Statistics.dyadicEntranceGrid m) hi a j q.2
    · obtain ⟨j,hj,hE⟩ := hex
      rw [P.gridEntranceTime_eq_of_event _ hi a hj q.2 hE] at hm
      exact hq m j hj hE t ⟨hm.le,ht.2⟩ z hz
    · rw [P.gridEntranceTime_eq_one_of_no_event _ hi a _ q.2 hex] at hm
      exact False.elim ((not_lt_of_ge ht.2) hm)
  exact ProphetSecretary.Probability.le_lowerLimitEnvelope_of_eventual _ q (abs_nonneg _) hqB hErr

/-- The envelope also controls the actual post-jump state at the entrance. -/
theorem Instance.trueDesignEntranceFutureError_dominates_postEntrance (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ} (hlo : 0 ≤ lo) (hlohi : lo≤hi) :
    ∀ᵐ q ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n),
      P.trueCriticalEntrance hi a q.2 < 1 → ∀ z∈Icc lo hi,
      let σ := P.trueCriticalEntrance hi a q.2
      |(totalEmpiricalInstance (reservoirCoordinates.symm q.1)).continuationValue
          (ProphetSecretary.Probability.strictPendingClockSet σ q.2) (1-σ) 1 z -
        P.continuationValue (ProphetSecretary.Probability.strictPendingClockSet σ q.2) (1-σ) 1 z| ≤
      P.trueDesignEntranceFutureError k lo hi a q := by
  have hP := P.integrable_maximum_of_bounded hbound
  filter_upwards [P.trueDesignEntranceFutureError_dominates_later (k:=k) hbound hlo hlohi] with q hq
  intro hσ1 z hz
  let σ := P.trueCriticalEntrance hi a q.2
  let Q := totalEmpiricalInstance (reservoirCoordinates.symm q.1)
  have hQ := totalEmpiricalInstance_integrable (reservoirCoordinates.symm q.1)
  have hz0 : 0≤z := hlo.trans hz.1
  have hlim := continuous_abs.continuousAt.tendsto.comp
    ((ProphetSecretary.Probability.pendingContinuationValue_tendsto_right Q hQ hz0 q.2 σ).sub
      (ProphetSecretary.Probability.pendingContinuationValue_tendsto_right P hP hz0 q.2 σ))
  have hNear : ∀ᶠ t in 𝓝[>] σ, σ<t ∧ t≤1 := by
    have h1 : ∀ᶠ t in 𝓝 σ, t<1 := isOpen_Iio.mem_nhds hσ1
    filter_upwards [self_mem_nhdsWithin (a:=σ) (s:=Ioi σ),h1.filter_mono nhdsWithin_le_nhds] with t ht ht1
    exact ⟨ht,ht1.le⟩
  have hB : ∀ᶠ t in 𝓝[>] σ,
      |Q.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (max 0 (1-t)) 1 z -
        P.continuationValue (ProphetSecretary.Probability.pendingClockSet t q.2) (max 0 (1-t)) 1 z| ≤
      P.trueDesignEntranceFutureError k lo hi a q := by
    filter_upwards [hNear] with t ht
    rw [max_eq_right (sub_nonneg.mpr ht.2)]
    exact hq t ht z hz
  have h := le_of_tendsto hlim hB
  have hσ : σ≤1 := hσ1.le
  rw [max_eq_right (sub_nonneg.mpr hσ)] at h
  exact h

theorem Instance.trueDesignEntranceFutureError_moment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ}
    (hlo : 0≤lo) (hlohi : lo≤hi) (hhi : 0<hi) (ha : 0≤a) {p : ℕ} (hp : p=2) :
    Integrable (fun q => P.trueDesignEntranceFutureError k lo hi a q^p)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ q, P.trueDesignEntranceFutureError k lo hi a q^p ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let E : ℕ → (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ := fun m =>
    P.trueDesignGridEntranceError k (ProphetSecretary.Statistics.dyadicEntranceGrid m) lo hi a (2^m)
  have hEm (m) : Measurable (E m) := P.measurable_trueDesignGridEntranceError _
    (ProphetSecretary.Statistics.dyadicEntranceGrid_monotone m) lo hi a _
  have hE0 (m q) : 0≤E m q := P.trueDesignGridEntranceError_nonnegative _ lo hi a _ q
  have hEB (m) : ∀ᵐ q ∂μ, E m q ≤ 2*(n:ℝ) := P.trueDesignGridEntranceError_bounded hbound _ lo hi a _
    (fun j _ => ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j)
  have hGrid (m) := P.trueDesignGridEntranceError_moment (k:=k) hbound hlo hlohi hhi ha _
    (ProphetSecretary.Statistics.dyadicEntranceGrid_monotone m) (2^m)
    (fun j _ => ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j) hp
  have hp0 : 0<p := by subst p; omega
  have hK := trueDesignRestartMomentBound_nonnegative k (lo:=lo) hhi ha p
  have h := ProphetSecretary.Probability.weighted_lowerLimitEnvelope_moment μ
    (E:=E) (W:=fun _ _ => (1:ℝ)) (w:=fun _ => (1:ℝ))
    hEm (fun _ => measurable_const) measurable_const hE0 (fun _ _ => zero_le_one) (fun _ => zero_le_one)
    (D:=2*(n:ℝ)) (C:=1) (K:=trueDesignRestartMomentBound k lo hi a p)
    (by positivity) zero_le_one hK hEB (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => tendsto_const_nhds) hp0
    (fun m => by simpa only [one_mul] using (hGrid m).1)
    (fun m => by simpa only [one_mul] using (hGrid m).2)
  change Integrable (fun q => ProphetSecretary.Probability.lowerLimitEnvelope E q^p) μ ∧
    (∫ q, ProphetSecretary.Probability.lowerLimitEnvelope E q^p ∂μ) ≤ _
  simpa only [one_mul] using h

/-- The remaining-size weighted second moment passes to the post-arrival state. -/
theorem Instance.trueDesignEntranceFutureError_weighted_moment (P : Instance n)
    (hbound : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {lo hi a : ℝ}
    (hlo : 0≤lo) (hlohi : lo≤hi) (hhi : 0<hi) (ha : 0≤a) {p : ℕ} (hp : p=2) :
    Integrable (fun q => P.entranceRemainingSize hi a q.2 * P.trueDesignEntranceFutureError k lo hi a q^p)
      ((P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ∧
    (∫ q, P.entranceRemainingSize hi a q.2 * P.trueDesignEntranceFutureError k lo hi a q^p
      ∂(P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)) ≤
      trueDesignRestartMomentBound k lo hi a p * (a*(1+P.totalFirstMoment)/hi) := by
  let μ := (P.trainingCoordinateLaw k).prod (Instance.clocksLaw n)
  let E : ℕ → (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ := fun m =>
    P.trueDesignGridEntranceError k (ProphetSecretary.Statistics.dyadicEntranceGrid m) lo hi a (2^m)
  let W : ℕ → (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ := fun m =>
    P.gridEntranceSize k (ProphetSecretary.Statistics.dyadicEntranceGrid m) hi a (2^m)
  let w : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → ℝ := fun q => P.entranceRemainingSize hi a q.2
  have hP := P.integrable_maximum_of_bounded hbound
  have hEm (m) : Measurable (E m) := P.measurable_trueDesignGridEntranceError _
    (ProphetSecretary.Statistics.dyadicEntranceGrid_monotone m) lo hi a _
  have hWm (m) : Measurable (W m) := by
    apply Finset.measurable_sum
    intro j _
    exact ((P.stronglyMeasurable_gridEntranceSizeMultiplier (k:=k) _
      (ProphetSecretary.Statistics.dyadicEntranceGrid_monotone m) hi a j).mono
      (ProphetSecretary.Probability.observedClockSigma_le _)).measurable
  have hwm : Measurable w := (P.measurable_entranceRemainingSize hi a).comp measurable_snd
  have hE0 (m q) : 0≤E m q := P.trueDesignGridEntranceError_nonnegative _ lo hi a _ q
  have hW0 (m q) : 0≤W m q := by
    apply Finset.sum_nonneg
    intro j _
    exact (P.gridEntranceSizeMultiplier_mem (k:=k) _ hi a j
      (ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j).1
      (ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j).2.le q).1
  have hw0 (q) : 0≤w q := (P.entranceRemainingSize_mem hi a q.2).1
  have hEB (m) : ∀ᵐ q ∂μ, E m q ≤ 2*(n:ℝ) := P.trueDesignGridEntranceError_bounded hbound _ lo hi a _
    (fun j _ => ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j)
  have hwB : ∀ᵐ q ∂μ, w q≤P.totalFirstMoment+1 :=
    Eventually.of_forall fun q => (P.entranceRemainingSize_mem hi a q.2).2
  have hWL : ∀ᵐ q ∂μ, Tendsto (fun m => W m q) atTop (𝓝 (w q)) := by
    have hp : MeasurePreserving (Prod.snd : (((Fin n × Fin k) → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ)) μ
      (Instance.clocksLaw n) := measurePreserving_snd
    have h := hp.quasiMeasurePreserving.ae (P.dyadic_gridEntranceSize_tendsto_post (k:=k) (a:=a) hP hhi.le)
    exact h.mono fun q hq => hq q.1
  have hGrid (m) := P.trueDesignGridEntrance_weightedError_moment (k:=k) hbound hlo hlohi hhi ha _
    (ProphetSecretary.Statistics.dyadicEntranceGrid_monotone m) (2^m)
    (fun j _ => ProphetSecretary.Statistics.dyadicEntranceGrid_mem m j) hp
  have hp0 : 0<p := by subst p; omega
  have hK : 0 ≤ trueDesignRestartMomentBound k lo hi a p * (a*(1+P.totalFirstMoment)/hi) :=
    mul_nonneg (trueDesignRestartMomentBound_nonnegative k (lo:=lo) hhi ha p)
      (div_nonneg (mul_nonneg ha (by linarith [P.totalFirstMoment_nonnegative])) hhi.le)
  have h := ProphetSecretary.Probability.weighted_lowerLimitEnvelope_moment μ
    (E:=E) (W:=W) (w:=w) hEm hWm hwm hE0 hW0 hw0
    (D:=2*(n:ℝ)) (C:=P.totalFirstMoment+1)
    (K:=trueDesignRestartMomentBound k lo hi a p * (a*(1+P.totalFirstMoment)/hi))
    (by positivity) (by linarith [P.totalFirstMoment_nonnegative]) hK hEB hwB hWL hp0
    (fun m => (hGrid m).1) (fun m => (hGrid m).2)
  exact h

end ProphetSecretary.Model
