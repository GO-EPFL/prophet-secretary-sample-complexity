import ProphetSecretary.Probability.NormalizedScoreResponse

/-!
# Globally bounded representatives of almost-surely bounded scores

Clipping a score to `[-1,1]` preserves it almost surely.
Its mean, information, likelihood laws and complete-score duration
expectations are unchanged. Thus global totalizations do not restrict
the hypotheses of the finite lower-bound criterion.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace ProphetSecretary.Probability

noncomputable def boundedScoreRepresentative (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  max (-1) (min 1 (s x))

lemma measurable_boundedScoreRepresentative {s : ℝ → ℝ} (hs : Measurable s) :
    Measurable (boundedScoreRepresentative s) := measurable_const.max (measurable_const.min hs)

lemma boundedScoreRepresentative_abs_le_one (s : ℝ → ℝ) (x : ℝ) : |boundedScoreRepresentative s x|≤1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

lemma boundedScoreRepresentative_eq_ae (μ : Measure ℝ) (s : ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ,|s x|≤1) : boundedScoreRepresentative s=ᵐ[μ]s := by
  filter_upwards [hs] with x hx
  unfold boundedScoreRepresentative
  rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

lemma information_congr_ae {n : ℕ} (μ : Fin n → Measure ℝ) (g h : Fin n → ℝ → ℝ)
    (hEq : ∀ i,g i=ᵐ[μ i]h i) : information μ g=information μ h := by
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae ((hEq i).mono (fun _ hx => congrArg (fun r : ℝ => r^2) hx))

end ProphetSecretary.Probability

namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

lemma RandomizedPolicy.expectedDurationScore_congr_ae (π : RandomizedPolicy n) (P : Instance n)
    (g h : Fin n → ℝ → ℝ) (hEq : ∀ i,g i=ᵐ[P.law i]h i) :
    π.expectedDurationScore P g=π.expectedDurationScore P h := by
  have hAll : ∀ᵐ x ∂P.valuesLaw,∀ i,g i (x i)=h i (x i) := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hEq i)
  have hProj : MeasurePreserving (fun ω : π.World => ω.1) (P.worldLaw π.seedLaw) P.valuesLaw := measurePreserving_fst
  apply integral_congr_ae
  filter_upwards [hProj.quasiMeasurePreserving.ae hAll] with ω hω
  have hScore : completeScore g ω.1=completeScore h ω.1 := Finset.sum_congr rfl (fun i _ => hω i)
  exact congrArg (fun z => z*π.realizedDuration ω) hScore

lemma Instance.likelihoodWidePath_congr_ae (P : Instance n) (g h : Fin n → ℝ → ℝ)
    (hg : ∀ i,Measurable (g i)) (hh : ∀ i,Measurable (h i))
    (gb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hb : ∀ i,∀ᵐ x ∂P.law i,|h i x|≤1)
    (gm : ∀ i,(∫ x,g i x ∂P.law i)=0) (hm : ∀ i,(∫ x,h i x ∂P.law i)=0)
    (hEq : ∀ i,g i=ᵐ[P.law i]h i) (θ : ℝ) :
    P.likelihoodWidePath g hg gb gm θ=P.likelihoodWidePath h hh hb hm θ := by
  apply Instance.eq_of_law_eq
  funext i
  apply withDensity_congr_ae
  filter_upwards [hEq i] with x hx
  change ENNReal.ofReal (1+halfParameter θ*g i x)=ENNReal.ofReal (1+halfParameter θ*h i x)
  rw [hx]

end ProphetSecretary.Model
