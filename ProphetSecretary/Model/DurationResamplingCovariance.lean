import ProphetSecretary.Probability.ResamplingCovariance
import ProphetSecretary.Model.ThresholdSelectionMonotonicity
import ProphetSecretary.Model.ClippedOutcomeObservables

/-!
# Absolute duration covariance for increasing displays

The covariance identity concerns actual complete executions under the product
law. The complete value score is an analytical random variable and is never
supplied as information to the policy.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

/-- The coordinate form of the duration resampling identity in `lem:nonzero`. -/
theorem thresholdPolicy.display_duration_resampling_covariance
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (hθ : (thresholdPolicy θ).IsMeasurable)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i,Measurable (f i)) (hfM : ∀ i,Monotone (f i))
    (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν] (i : Fin n)
    (y : ℝ → ℝ) (hy : Measurable y) (hyB : ∀ a,|y a|≤1) (hyM : Monotone y) :
    let π := (thresholdPolicy θ).pullbackValuesBy id (fun _ => f)
    (∫ z : World n Seed × ℝ, |y (z.1.1 i)-y z.2| *
      |π.stoppingTime z.1.2.2 Finset.univ z.1.1 z.1.2.1-
        π.stoppingTime z.1.2.2 Finset.univ (Function.update z.1.1 i z.2) z.1.2.1|
      ∂(P.worldLaw ν).prod (P.law i))=
      2*(∫ ω : World n Seed,((∫ a,y a ∂P.law i)-y (ω.1 i))*
        π.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 ∂P.worldLaw ν) := by
  let π := (thresholdPolicy θ).pullbackValuesBy id (fun _ => f)
  have hπ : π.IsMeasurable := (thresholdPolicy θ).pullbackValuesBy_isMeasurable hθ id measurable_id
    (fun _ => f) (fun j => (hf j).comp measurable_snd)
  let F : World n Seed → ℝ := fun ω => boundedOfferValue 1 (π.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1)
  have hF : Measurable F := (boundedOfferValue 1).continuous.measurable.comp
    (π.measurable_stoppingTime hπ (by fun_prop) (fun j => by fun_prop) (fun j => by fun_prop) Finset.univ)
  have hFB : ∀ ω,|F ω|≤1 := fun ω => by
    rw [abs_of_nonneg (boundedOfferValue_mem_range 1 _).1]
    exact (boundedOfferValue_mem_range 1 _).2
  have hAnti : ∀ ω : World n Seed,Antitone (fun a => F (Instance.replaceValue i (ω,a))) := by
    intro ω a b hab
    have h := thresholdPolicy.display_stoppingTime_antitone_candidate θ f hfM ω.2.2 Finset.univ ω.1 ω.2.1 i hab
    change min (max 0 _) 1≤min (max 0 _) 1
    exact min_le_min_right _ (max_le_max_left _ h)
  have h := P.resampling_absolute_covariance ν i y hy hyB hyM F hF hFB hAnti
  have hEq : ∀ᵐ ω : World n Seed ∂P.worldLaw ν,
      F ω=π.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1 := by
    filter_upwards [P.world_clocks_mem_unitInterval ν] with ω hu
    exact boundedOfferValue_eq 1 ⟨π.stoppingTime_nonneg _ _ _ _ (fun j => (hu j).1),π.stoppingTime_le_one _ _ _ _⟩
  have hEq' := (P.replaceValue_measurePreserving ν i).quasiMeasurePreserving.ae hEq
  have hEqOld := (measurePreserving_fst (μ:=P.worldLaw ν) (ν:=P.law i)).quasiMeasurePreserving.ae hEq
  have hleft : (fun z : World n Seed × ℝ => |y (z.1.1 i)-y z.2| * |F z.1-F (Instance.replaceValue i z)|)=ᵐ[
      (P.worldLaw ν).prod (P.law i)]
      (fun z => |y (z.1.1 i)-y z.2| * |π.stoppingTime z.1.2.2 Finset.univ z.1.1 z.1.2.1-
        π.stoppingTime z.1.2.2 Finset.univ (Function.update z.1.1 i z.2) z.1.2.1|) := by
    filter_upwards [hEqOld,hEq'] with z ho hn
    rw [ho,hn]
    rfl
  rw [integral_congr_ae hleft] at h
  rw [integral_congr_ae (hEq.mono fun ω hω => congrArg
    (fun a => ((∫ x,y x ∂P.law i)-y (ω.1 i))*a) hω)] at h
  exact h

end ProphetSecretary.Model

namespace ProphetSecretary.Model
variable {n : ℕ} {Seed : Type*} [MeasurableSpace Seed]

/-- The coordinate selection counterpart, with the same complete online world. -/
theorem thresholdPolicy.display_selection_resampling_covariance
    (θ : Seed → Finset (Fin n) → ℝ → Fin n → ℝ)
    (hθ : (thresholdPolicy θ).IsMeasurable)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i,Measurable (f i)) (hfM : ∀ i,Monotone (f i))
    (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν] (i : Fin n)
    (y : ℝ → ℝ) (hy : Measurable y) (hyB : ∀ a,|y a|≤1) (hyM : Monotone y) :
    let π := (thresholdPolicy θ).pullbackValuesBy id (fun _ => f)
    let I : World n Seed → ℝ := fun ω => if π.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then 1 else 0
    (∫ z : World n Seed × ℝ, |y (z.1.1 i)-y z.2| * |I z.1-I (Instance.replaceValue i z)|
      ∂(P.worldLaw ν).prod (P.law i))=
      2*(∫ ω : World n Seed,(y (ω.1 i)-(∫ a,y a ∂P.law i))*I ω ∂P.worldLaw ν) := by
  let π := (thresholdPolicy θ).pullbackValuesBy id (fun _ => f)
  let I : World n Seed → ℝ := fun ω => if π.ActualSelects ω.2.2 Finset.univ ω.1 ω.2.1 i then 1 else 0
  have hπ : π.IsMeasurable := (thresholdPolicy θ).pullbackValuesBy_isMeasurable hθ id measurable_id
    (fun _ => f) (fun j => (hf j).comp measurable_snd)
  have hI : Measurable I := Measurable.ite
    (π.measurableSet_actualSelects hπ (by fun_prop) (fun j => by fun_prop) (fun j => by fun_prop) Finset.univ i)
    measurable_const measurable_const
  have hIB : ∀ ω,|-I ω|≤1 := fun ω => by dsimp only [I]; split_ifs <;> norm_num
  have hAnti : ∀ ω : World n Seed,Antitone (fun a => -I (Instance.replaceValue i (ω,a))) := by
    intro ω a b hab
    have h := thresholdPolicy.display_selectionIndicator_mono_candidate θ f hfM ω.2.2 Finset.univ ω.1 ω.2.1 i hab
    exact neg_le_neg h
  have h := P.resampling_absolute_covariance ν i y hy hyB hyM (fun ω => -I ω) hI.neg hIB hAnti
  have hAbs : ∀ z : World n Seed × ℝ,|-I z.1- -I (Instance.replaceValue i z)|=
      |I z.1-I (Instance.replaceValue i z)| := by intro z; rw [neg_sub_neg,abs_sub_comm]
  simp_rw [hAbs] at h
  have he : (fun ω : World n Seed => ((∫ a,y a ∂P.law i)-y (ω.1 i))*(-I ω))=
      fun ω => (y (ω.1 i)-(∫ a,y a ∂P.law i))*I ω := by funext ω; ring
  rw [he] at h
  exact h

end ProphetSecretary.Model
