import ProphetSecretary.Model.CandidateSelectionVariation
import ProphetSecretary.Probability.ResamplingTerminalWindow

/-!
# Averaging fixed candidate-clock comparisons

The analytical resampling variations are measurable bounded functions of
the complete offer vector, clocks, and one fresh candidate value.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Policy.resamplingDurationVariation (π : Policy Unit n) (i : Fin n)
    (y : ℝ → ℝ) (z : World n Unit×ℝ) : ℝ :=
  |y (z.1.1 i)-y z.2| * |π.stoppingTime () Finset.univ z.1.1 z.1.2.1-
    π.stoppingTime () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1|

noncomputable def Policy.resamplingSelectionVariation (π : Policy Unit n) (i : Fin n)
    (y : ℝ → ℝ) (z : World n Unit×ℝ) : ℝ :=
  |y (z.1.1 i)-y z.2| * |(if π.ActualSelects () Finset.univ z.1.1 z.1.2.1 i then (1:ℝ) else 0)-
    (if π.ActualSelects () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1 i then 1 else 0)|

lemma Policy.resamplingDurationVariation_measurable (π : Policy Unit n) (hπ : π.IsMeasurable)
    (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y) : Measurable (π.resamplingDurationVariation i y) := by
  have hY : Measurable (fun z : World n Unit×ℝ => y (z.1.1 i)-y z.2) :=
    (hy.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).sub (hy.comp measurable_snd)
  have h₁ : Measurable (fun z : World n Unit×ℝ => π.stoppingTime () Finset.univ z.1.1 z.1.2.1) :=
    π.measurable_stoppingTime hπ measurable_const (fun j => by fun_prop) (fun j => by fun_prop) Finset.univ
  have h₂ : Measurable (fun z : World n Unit×ℝ => π.stoppingTime () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1) :=
    π.measurable_stoppingTime hπ measurable_const (fun j => by fun_prop) (fun j => by fun_prop) Finset.univ
  change Measurable (fun z : World n Unit×ℝ => |y (z.1.1 i)-y z.2| * |π.stoppingTime () Finset.univ z.1.1 z.1.2.1-
    π.stoppingTime () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1|)
  simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.mul_def,Function.comp_def] using hY.norm.mul (h₁.sub h₂).norm

lemma Policy.resamplingSelectionVariation_measurable (π : Policy Unit n) (hπ : π.IsMeasurable)
    (i : Fin n) (y : ℝ → ℝ) (hy : Measurable y) : Measurable (π.resamplingSelectionVariation i y) := by
  have hY : Measurable (fun z : World n Unit×ℝ => y (z.1.1 i)-y z.2) :=
    (hy.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).sub (hy.comp measurable_snd)
  have h₁ : Measurable (fun z : World n Unit×ℝ => if π.ActualSelects () Finset.univ z.1.1 z.1.2.1 i then (1:ℝ) else 0) :=
    Measurable.ite (π.measurableSet_actualSelects hπ measurable_const (fun j => by fun_prop)
      (fun j => by fun_prop) Finset.univ i) measurable_const measurable_const
  have h₂ : Measurable (fun z : World n Unit×ℝ => if π.ActualSelects () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1 i then (1:ℝ) else 0) :=
    Measurable.ite (π.measurableSet_actualSelects hπ measurable_const (fun j => by fun_prop)
      (fun j => by fun_prop) Finset.univ i) measurable_const measurable_const
  change Measurable (fun z : World n Unit×ℝ => |y (z.1.1 i)-y z.2| * |(if π.ActualSelects () Finset.univ z.1.1 z.1.2.1 i then (1:ℝ) else 0)-
    (if π.ActualSelects () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1 i then 1 else 0)|)
  simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.mul_def,Function.comp_def] using hY.norm.mul (h₁.sub h₂).norm

lemma Policy.resamplingDurationVariation_forceClock (π : Policy Unit n) (i : Fin n) (y : ℝ → ℝ)
    (t : ℝ) (z : World n Unit×ℝ) :
    π.resamplingDurationVariation i y (forceCandidateClock i t z)=
      |y (z.1.1 i)-y z.2| * π.candidateDurationDifference i t z := rfl

lemma Policy.resamplingSelectionVariation_forceClock (π : Policy Unit n) (i : Fin n) (y : ℝ → ℝ)
    (t : ℝ) (z : World n Unit×ℝ) :
    π.resamplingSelectionVariation i y (forceCandidateClock i t z)=
      π.candidateDisagreementWeight i y t z := rfl

lemma Policy.resamplingSelectionVariation_bounds (π : Policy Unit n) (i : Fin n)
    (y : ℝ → ℝ) (hy : ∀ a,y a∈Icc (0:ℝ) 1) (z : World n Unit×ℝ) :
    π.resamplingSelectionVariation i y z∈Icc (0:ℝ) 1 := by
  have he := π.resamplingSelectionVariation_forceClock i y (z.1.2.1 i) z
  have hClock : forceCandidateClock i (z.1.2.1 i) z=z := by
    simp only [forceCandidateClock,Instance.replaceClock,Function.update_eq_self]
  rw [hClock] at he
  rw [he]
  exact π.candidateDisagreementWeight_bounds i y hy _ z

lemma Policy.resamplingDurationVariation_bounds_ae (π : Policy Unit n) (P : Instance n) (i : Fin n)
    (y : ℝ → ℝ) (hy : ∀ a,y a∈Icc (0:ℝ) 1) :
    ∀ᵐ z : World n Unit×ℝ ∂(P.worldLaw (Measure.dirac ())).prod (P.law i),
      π.resamplingDurationVariation i y z∈Icc (0:ℝ) 1 := by
  filter_upwards [(measurePreserving_fst (μ:=P.worldLaw (Measure.dirac ())) (ν:=P.law i)).quasiMeasurePreserving.ae
    (P.world_clocks_mem_unitInterval (Measure.dirac ()))] with z hz
  have hτ0 := π.stoppingTime_nonneg () Finset.univ z.1.1 z.1.2.1 (fun j => (hz j).1)
  have hτ1 := π.stoppingTime_nonneg () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1 (fun j => (hz j).1)
  have hd : |π.stoppingTime () Finset.univ z.1.1 z.1.2.1-
      π.stoppingTime () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1|≤1 :=
    abs_le.mpr ⟨by linarith only [hτ0,π.stoppingTime_le_one () Finset.univ (Function.update z.1.1 i z.2) z.1.2.1],
      by linarith only [hτ1,π.stoppingTime_le_one () Finset.univ z.1.1 z.1.2.1]⟩
  refine ⟨mul_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  exact mul_le_one₀ (candidateScoreVariation_bound y hy _ _) (abs_nonneg _) hd

end ProphetSecretary.Model
