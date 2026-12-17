import ProphetSecretary.Statistics.DiscreteValidationMoments

/-!
# Validation error with a varying first block and target

The population category probabilities are measurable integrals of the
jointly measurable profiles. The ceiling rank is handled by a finite
counted order statistic before using the fixed-parameter moment bounds.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model ProphetSecretary.Probability
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {J m : ℕ}

lemma parameterizedValidationCategory_measurable
    (t : Ω → Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun p : Ω×Y => t p.1 p.2 j)) :
    Measurable (fun p : Ω×(Y×ℝ) => orderedDurationIndex (t p.1 p.2.1) p.2.2) :=
  measurable_orderedDurationIndex (fun j => (ht j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)

lemma parameterizedValidation_mass_measurable (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Ω → Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun p : Ω×Y => t p.1 p.2 j))
    (S : Set (Fin (J+2))) :
    Measurable (fun q => (validationCategoryLaw μ (t q)).real S) := by
  have hS : MeasurableSet S := Set.toFinite S |>.measurableSet
  have hCat := parameterizedValidationCategory_measurable t ht
  have hF : Measurable (fun p : Ω×(Y×ℝ) =>
      if orderedDurationIndex (t p.1 p.2.1) p.2.2∈S then (1:ℝ) else 0) :=
    Measurable.ite (hCat hS) measurable_const measurable_const
  have hM : Measurable (fun q => ∫ z : Y×ℝ,
      (if orderedDurationIndex (t q z.1) z.2∈S then (1:ℝ) else 0) ∂μ.prod Instance.uniformClock) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  convert hM using 1
  funext q
  have hq : Measurable (fun z : Y×ℝ => orderedDurationIndex (t q z.1) z.2) :=
    hCat.comp (measurable_const.prodMk measurable_id)
  rw [validationCategoryLaw,map_measureReal_apply hq hS]
  have hInd := integral_indicator_one (μ:=μ.prod Instance.uniformClock) (hq hS)
  simpa only [Set.indicator_apply,mem_preimage,Pi.one_apply] using hInd.symm

lemma categoricalCDFPoint_eq (ν : Measure (Fin (J+2))) (c : Fin (J+2)) (u : ℝ) :
    categoricalCDFPoint ν (c,u)=ν.real (Iio c)+u*ν.real {c} := by
  have hSingleton : (categoricalRealLaw ν).real {(c.val:ℝ)}=ν.real {c} := by
    rw [categoricalRealLaw,map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
    congr 1
    ext j
    simp only [mem_preimage,mem_singleton_iff,Nat.cast_inj,Fin.ext_iff]
  unfold categoricalCDFPoint randomizedCDF
  rw [categoricalRealLaw_open,hSingleton]

lemma parameterizedValidationAuxiliaryPoint_measurable (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Ω → Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun p : Ω×Y => t p.1 p.2 j)) :
    Measurable (fun p : Ω×((Y×ℝ)×ℝ) => validationAuxiliaryPoint μ (t p.1) p.2) := by
  have hOpen : Measurable (fun p : Ω×Fin (J+2) => (validationCategoryLaw μ (t p.1)).real (Iio p.2)) :=
    measurable_from_prod_countable_left (fun c => parameterizedValidation_mass_measurable μ t ht (Iio c))
  have hAtom : Measurable (fun p : Ω×Fin (J+2) => (validationCategoryLaw μ (t p.1)).real {p.2}) :=
    measurable_from_prod_countable_left (fun c => parameterizedValidation_mass_measurable μ t ht {c})
  have hCat : Measurable (fun p : Ω×((Y×ℝ)×ℝ) => orderedDurationIndex (t p.1 p.2.1.1) p.2.1.2) :=
    (parameterizedValidationCategory_measurable t ht).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hInput := measurable_fst.prodMk hCat
  have h := (hOpen.comp hInput).add ((measurable_snd.comp measurable_snd).mul (hAtom.comp hInput))
  convert h using 1
  funext p
  exact categoricalCDFPoint_eq _ _ _

set_option maxHeartbeats 800000 in
/-- The actual error is jointly measurable when both the profile and target
vary with independent offline information. -/
theorem measurable_parameterized_discreteValidationError (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Ω → Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun p : Ω×Y => t p.1 p.2 j))
    (hm : 0<m) (ρ : Ω → ℝ) (hρM : Measurable ρ) (hρ : ∀ q,ρ q∈Ioc (0:ℝ) 1) :
    Measurable (fun p : Ω×(Fin m → (Y×ℝ)×ℝ) =>
      discreteValidationError μ (t p.1) hm (ρ p.1) (hρ p.1) p.2) := by
  let F : Ω×((Y×ℝ)×ℝ) → ℝ := fun p => validationAuxiliaryPoint μ (t p.1) p.2
  have hAux : Measurable F := parameterizedValidationAuxiliaryPoint_measurable μ t ht
  let points : (Ω×(Fin m → (Y×ℝ)×ℝ)) → Fin m → ℝ := fun p i => F (p.1,p.2 i)
  have hPoints : Measurable points := by
    apply measurable_pi_lambda
    intro i
    have hInput : Measurable (fun p : Ω×(Fin m → (Y×ℝ)×ℝ) => (p.1,p.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    simpa only [points,Function.comp_def] using hAux.comp hInput
  have hSort : Measurable (fun p : Fin m×(Fin m → ℝ) => (countedOrderStatistic p.1 p.2).1) := by
    apply measurable_from_prod_countable_right
    intro k
    simpa only [countedOrderStatistic_value] using
      (measurable_sampleOrderStatistic (α:=ℝ) (k.val+1) (by omega) (by simp))
  have hRank : Measurable (fun p : Ω×(Fin m → (Y×ℝ)×ℝ) => validationQuantileRank m (ρ p.1)) :=
    (measurable_const.mul (hρM.comp measurable_fst)).nat_ceil
  have hPos := (measurable_of_countable (fun r => validationDescendingPosition m r hm)).comp hRank
  have hM := (hSort.comp (hPos.prodMk hPoints)).sub (hρM.comp measurable_fst)
  have hEq : (fun p : Ω×(Fin m → (Y×ℝ)×ℝ) =>
      discreteValidationError μ (t p.1) hm (ρ p.1) (hρ p.1) p.2)=
      fun p => (countedOrderStatistic (validationDescendingPosition m (validationQuantileRank m (ρ p.1)) hm)
        (points p)).1-ρ p.1 := by
    funext p
    have hr := validationQuantileRank_bounds hm (hρ p.1)
    dsimp only [discreteValidationError,uniformQuantile,points,F]
    rw [countedOrderStatistic_value]
    simp only [validationDescendingPosition_eq hm hr.1 hr.2]
    congr 2
    omega
  rw [hEq]
  simpa only [Function.comp_def,Pi.sub_def] using hM

end ProphetSecretary.Statistics.Calibration

namespace ProphetSecretary.Statistics.Calibration
open MeasureTheory Set
open ProphetSecretary.Model ProphetSecretary.Probability
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {J m : ℕ}

lemma discreteValidationError_abs_le_one (μ : Measure Y) [IsProbabilityMeasure μ]
    (t : Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun y => t y j))
    (hm : 0<m) (ρ : ℝ) (hρ : ρ∈Ioc (0:ℝ) 1)
    (z : Fin m → (Y×ℝ)×ℝ) (hz : ∀ i,(z i).2∈Icc (0:ℝ) 1) :
    |discreteValidationError μ t hm ρ hρ z|≤1 := by
  haveI := validationCategoryLaw_probability μ t ht
  have hUnit : ∀ i,validationAuxiliaryPoint μ t (z i)∈Icc (0:ℝ) 1 := by
    intro i
    have h := categoricalCDFPoint_mem (validationCategoryLaw μ t)
      (orderedDurationIndex (t (z i).1.1) (z i).1.2) (hz i)
    exact ⟨measureReal_nonneg.trans h.1,h.2.trans measureReal_le_one⟩
  let r := validationQuantileRank m ρ
  have hr := validationQuantileRank_bounds hm hρ
  have hQ : uniformQuantile m r hr.1 hr.2 (fun i => validationAuxiliaryPoint μ t (z i))∈Icc (0:ℝ) 1 := by
    obtain ⟨i,hi⟩ := sampleOrderStatistic_attained (m+1-r) (by omega)
      (by simp only [Fintype.card_fin]; omega) (fun i => validationAuxiliaryPoint μ t (z i))
    change sampleOrderStatistic _ _ _ _∈Icc (0:ℝ) 1
    rw [hi]
    exact hUnit i
  change |uniformQuantile m r hr.1 hr.2 (fun i => validationAuxiliaryPoint μ t (z i))-ρ|≤1
  exact abs_le.mpr ⟨by linarith only [hQ.1,hρ.2],by linarith only [hQ.2,hρ.1.le]⟩

lemma parameterized_discreteValidationError_bound_ae (η : Measure Ω) (μ : Measure Y)
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (t : Ω → Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun p : Ω×Y => t p.1 p.2 j))
    (hm : 0<m) (ρ : Ω → ℝ) (hρ : ∀ q,ρ q∈Ioc (0:ℝ) 1) :
    let D := Measure.pi (fun _ : Fin m => (μ.prod Instance.uniformClock).prod Instance.uniformClock)
    ∀ᵐ p : Ω×(Fin m → (Y×ℝ)×ℝ) ∂η.prod D,
      |discreteValidationError μ (t p.1) hm (ρ p.1) (hρ p.1) p.2|≤1 := by
  let D := Measure.pi (fun _ : Fin m => (μ.prod Instance.uniformClock).prod Instance.uniformClock)
  have hTags : MeasurePreserving (fun z : Fin m → (Y×ℝ)×ℝ => fun i => (z i).2) D (Instance.clocksLaw m) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_snd)
  have hTagUnit := hTags.quasiMeasurePreserving.ae (Instance.clocks_mem_unitInterval (n:=m))
  filter_upwards [(measurePreserving_snd (μ:=η) (ν:=D)).quasiMeasurePreserving.ae hTagUnit] with p hp
  exact discreteValidationError_abs_le_one μ (t p.1)
    (fun j => (ht j).comp (measurable_const.prodMk measurable_id)) hm (ρ p.1) (hρ p.1) p.2 hp

/-- Independence of the validation block from all offline parameters preserves
the uniform mean and mean-square calibration constants. -/
theorem parameterized_discreteValidationError_moments (η : Measure Ω) (μ : Measure Y)
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (t : Ω → Y → Fin (J+1) → ℝ) (ht : ∀ j,Measurable (fun p : Ω×Y => t p.1 p.2 j))
    (hm : 0<m) (ρ : Ω → ℝ) (hρM : Measurable ρ) (hρ : ∀ q,ρ q∈Ioc (0:ℝ) 1) :
    let D := Measure.pi (fun _ : Fin m => (μ.prod Instance.uniformClock).prod Instance.uniformClock)
    let g := fun p : Ω×(Fin m → (Y×ℝ)×ℝ) => discreteValidationError μ (t p.1) hm (ρ p.1) (hρ p.1) p.2
    |∫ p,g p ∂η.prod D|≤1/((m:ℝ)+1) ∧ (∫ p,(g p)^2 ∂η.prod D)≤2/(m:ℝ) := by
  let D := Measure.pi (fun _ : Fin m => (μ.prod Instance.uniformClock).prod Instance.uniformClock)
  let g := fun p : Ω×(Fin m → (Y×ℝ)×ℝ) => discreteValidationError μ (t p.1) hm (ρ p.1) (hρ p.1) p.2
  have hM : Measurable g := measurable_parameterized_discreteValidationError μ t ht hm ρ hρM hρ
  have hB : ∀ᵐ p ∂η.prod D,|g p|≤1 := parameterized_discreteValidationError_bound_ae η μ t ht hm ρ hρ
  have hI : Integrable g (η.prod D) := Integrable.of_bound hM.aestronglyMeasurable 1
    (hB.mono fun p hp => by simpa only [Real.norm_eq_abs] using hp)
  have hI2 : Integrable (fun p => (g p)^2) (η.prod D) := by
    apply Integrable.of_bound (hM.pow_const 2).aestronglyMeasurable 1
    filter_upwards [hB] with p hp
    simpa only [norm_pow,Real.norm_eq_abs,one_pow] using pow_le_one₀ (n:=2) (abs_nonneg (g p)) hp
  have hMom (q : Ω) : |∫ z,g (q,z) ∂D|≤1/((m:ℝ)+1) ∧ (∫ z,(g (q,z))^2 ∂D)≤2/(m:ℝ) :=
    discreteValidationError_moments μ (t q) (fun j => (ht j).comp (measurable_const.prodMk measurable_id)) hm (ρ q) (hρ q)
  constructor
  · rw [integral_prod _ hI]
    have h := norm_integral_le_of_norm_le_const (μ:=η) (f:=fun q => ∫ z,g (q,z) ∂D)
      (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using (hMom q).1)
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using h
  · rw [integral_prod _ hI2]
    have h := integral_mono_ae hI2.integral_prod_left (integrable_const (2/(m:ℝ)))
      (Filter.Eventually.of_forall fun q => (hMom q).2)
    simpa only [integral_const,probReal_univ,one_smul] using h

end ProphetSecretary.Statistics.Calibration
