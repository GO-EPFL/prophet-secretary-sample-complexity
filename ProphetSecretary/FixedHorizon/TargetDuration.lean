import ProphetSecretary.Statistics.FixedReferenceRatioMoments

/-! # Product-empirical duration variance for a frozen rule -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics ProphetSecretary.Statistics.Calibration

variable {n m : ℕ} [NeZero m]

noncomputable def targetDurationKernel (π : RandomizedPolicy n) (x : Fin n → ℝ) : ℝ :=
  π.boundedScalarKernel 1 x - π.boundedScalarKernel 0 x

lemma targetDurationKernel_measurable (π : RandomizedPolicy n) :
    Measurable (targetDurationKernel π) :=
  (π.measurable_boundedScalarKernel 1).sub (π.measurable_boundedScalarKernel 0)

lemma targetDurationKernel_bound (π : RandomizedPolicy n) (x : Fin n → ℝ) :
    |targetDurationKernel π x| ≤ 3 := by
  have h := (abs_sub _ _).trans
    (add_le_add (show |π.boundedScalarKernel 1 x| ≤ 1 + |(1:ℝ)| from
      by simpa only [Real.norm_eq_abs] using π.boundedScalarKernel_bound 1 x)
      (show |π.boundedScalarKernel 0 x| ≤ 1 + |(0:ℝ)| from
        by simpa only [Real.norm_eq_abs] using π.boundedScalarKernel_bound 0 x))
  unfold targetDurationKernel
  exact h.trans (by norm_num)

lemma targetDurationKernel_integral (π : RandomizedPolicy n) (P : Instance n)
    (hc : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    (∫ x, targetDurationKernel π x ∂P.valuesLaw) = π.expectedDuration P := by
  have hi (z : ℝ) : Integrable (π.boundedScalarKernel z) P.valuesLaw :=
    Integrable.of_bound (π.measurable_boundedScalarKernel z).aestronglyMeasurable _
      (Eventually.of_forall (π.boundedScalarKernel_bound z))
  unfold targetDurationKernel
  rw [integral_sub (hi 1) (hi 0),← π.scalarObjective_eq_boundedScalarKernel P hc,
      ← π.scalarObjective_eq_boundedScalarKernel P hc,
      π.scalarObjective_eq P (P.integrable_maximum_of_bounded hc),
      π.scalarObjective_eq P (P.integrable_maximum_of_bounded hc)]
  ring

lemma targetDurationKernel_empirical (π : RandomizedPolicy n) (a : Fin n × Fin m → ℝ)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) :
    empiricalProductAverage (targetDurationKernel π) a = π.expectedDuration (trainingInstance a) := by
  have hc : ∀ i,∀ᵐ x ∂(trainingInstance a).law i,x ≤ 1 :=
    totalEmpiricalInstance_bounded _ zero_le_one (fun i j => (ha (i,j)).2)
  rw [← targetDurationKernel_integral π (trainingInstance a) hc]
  have hp := totalEmpiricalValues_measurePreserving (reservoirCoordinates.symm a)
  have he := integral_map (μ := empiricalIndicesLaw n m) hp.measurable.aemeasurable
    (targetDurationKernel_measurable π).aestronglyMeasurable
  rw [hp.map_eq] at he
  unfold trainingInstance
  rw [he]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => congrArg (targetDurationKernel π) (by
    funext i
    exact (max_eq_right (ha (i,q i)).1).symm)

theorem target_duration_variance (π : RandomizedPolicy n) (P : Instance n)
    (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1) :
    let μ := P.trainingCoordinateLaw m
    let D := fun a => π.expectedDuration (trainingInstance a) - π.expectedDuration P
    Integrable (fun a => D a ^ 2) μ ∧ (∫ a, D a ^ 2 ∂μ) ≤ 9 / m := by
  let F := targetDurationKernel π
  let μ := P.trainingCoordinateLaw m
  have hF : Measurable F := targetDurationKernel_measurable _
  have hFb : ∀ x, |F x| ≤ ((3:ℝ≥0):ℝ) := by
    simpa using targetDurationKernel_bound π
  have hm := measurable_empiricalProductAverage (k:=m) hF
  have hmean := integral_empiricalProductAverage (k:=m) P hF 3 hFb
  rw [show (∫ x, F x ∂P.valuesLaw) = π.expectedDuration P from targetDurationKernel_integral π P hc] at hmean
  have hvar := variance_empiricalProductAverage_le (k:=m) P hF 3 hFb
  rw [variance_eq_integral hm.aemeasurable,hmean] at hvar
  have h2 : variance F P.valuesLaw ≤ 9 := by
    apply (variance_le_expectation_sq hF.aestronglyMeasurable).trans
    have hLp := MemLp.of_bound (μ:=P.valuesLaw) (p:=2) hF.aestronglyMeasurable 3
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using targetDurationKernel_bound π x)
    have hi := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hLp
    have h := integral_mono hi (integrable_const (9:ℝ)) (fun x => by
      change F x ^ 2 ≤ 9
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (targetDurationKernel_bound π x) 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by norm_num))
    simpa using h
  have hA : ∀ᵐ a ∂μ, empiricalProductAverage F a = π.expectedDuration (trainingInstance a) :=
    by
      have hn : ∀ᵐ a ∂P.trainingCoordinateLaw m, ∀ q, 0 ≤ a q := by
        apply ae_all_iff.mpr
        intro q
        exact (measurePreserving_eval (fun q : Fin n × Fin m => P.law q.1) q).quasiMeasurePreserving.ae
          (P.nonnegative q.1)
      filter_upwards [hn,P.training_array_cap_ae (k:=m) hc] with a ha hb
      exact targetDurationKernel_empirical _ _ (fun q => ⟨ha q,hb q⟩)
  let Y := fun a : Fin n × Fin m → ℝ => empiricalProductAverage F a - π.expectedDuration P
  have hY : Integrable (fun a => Y a ^ 2) μ := by
    apply Integrable.of_bound ((hm.sub_const _).pow_const 2).aestronglyMeasurable
      ((3 + |π.expectedDuration P|)^2)
    refine Eventually.of_forall fun a => ?_
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_sub _ _).trans
    have h := empiricalProductAverage_abs_le 3 hFb a
    exact add_le_add (by simpa using h) le_rfl
  have heq : (fun a => Y a^2) =ᵐ[μ]
      (fun a => (π.expectedDuration (trainingInstance a) - π.expectedDuration P)^2) :=
    hA.mono fun a ha => by simp only [Y,ha]
  refine ⟨hY.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  exact hvar.trans (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _))

end ProphetSecretary.FixedHorizon
