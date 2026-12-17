import ProphetSecretary.Probability.TrainingTiltHellinger
import ProphetSecretary.Probability.HellingerTesting

/-!
# Testing on the complete training array and an independent seed

Adding a common independent seed leaves the squared Hellinger distance
unchanged. The same bounded data statistic is evaluated under the two
actual tilted training laws. This includes a learner's complete random
tape, which is independent of the hidden sign.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace ProphetSecretary.Probability
open ProphetSecretary.Model
variable {n k : ℕ} {Seed : Type*} [MeasurableSpace Seed]

lemma measurable_trainingTiltDensity (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i)) (k : ℕ) (t : ℝ) :
    Measurable (trainingTiltDensity g k t) :=
  Finset.measurable_prod _ (fun q _ => (measurable_tiltFactor (hg q.1) t).comp (measurable_pi_apply q))

lemma integral_realDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p f : Ω → ℝ) (hp : Measurable p) (hp0 : ∀ᵐ x ∂μ,0≤p x) :
    (∫ x,f x ∂μ.withDensity (fun x => ENNReal.ofReal (p x)))=∫ x,p x*f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hp0] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

/-- The evaluator observes the same statistic under both signs. The
law of the independent seed need not be finite or discrete. -/
theorem trainingTilt_testing_le (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (g : Fin n → ℝ → ℝ) (hg : ∀ i,Measurable (g i))
    (hb : ∀ i,∀ᵐ x ∂P.law i,|g i x|≤1) (hm : ∀ i,(∫ x,g i x ∂P.law i)=0)
    {t : ℝ} (ht : |t|≤1/4)
    (f : (((Fin n × Fin k) → ℝ) × Seed) → ℝ) (hf : Measurable f)
    {B : ℝ} (hBound : ∀ d,|f d|≤B) :
    let μp := ((P.likelihoodWidePath g hg hb hm t).trainingCoordinateLaw k).prod ν
    let μm := ((P.likelihoodWidePath g hg hb hm (-t)).trainingCoordinateLaw k).prod ν
    |((∫ d,f d ∂μp)-(∫ d,f d ∂μm))/2|≤Real.sqrt (trainingTiltHellingerSquared P g k t)*
      Real.sqrt (((∫ d,(f d)^2 ∂μp)+(∫ d,(f d)^2 ∂μm))/2) := by
  let D := (((Fin n × Fin k) → ℝ) × Seed)
  let μ := (P.trainingCoordinateLaw k).prod ν
  let p : D → ℝ := fun d => trainingTiltDensity g k t d.1
  let q : D → ℝ := fun d => trainingTiltDensity g k (-t) d.1
  let μp := ((P.likelihoodWidePath g hg hb hm t).trainingCoordinateLaw k).prod ν
  let μm := ((P.likelihoodWidePath g hg hb hm (-t)).trainingCoordinateLaw k).prod ν
  have hNeg : |-t|≤1/4 := by simpa only [abs_neg] using ht
  have hp : Measurable p := (measurable_trainingTiltDensity g hg k t).comp measurable_fst
  have hq : Measurable q := (measurable_trainingTiltDensity g hg k (-t)).comp measurable_fst
  have hProj : MeasurePreserving (fun d : D => d.1) μ (P.trainingCoordinateLaw k) := measurePreserving_fst
  have hp0 : ∀ᵐ d ∂μ,0≤p d := hProj.quasiMeasurePreserving.ae
    (finiteTiltDensity_nonnegative_ae (fun a : Fin n × Fin k => P.law a.1) (fun a => g a.1) (fun a => hb a.1) ht)
  have hq0 : ∀ᵐ d ∂μ,0≤q d := hProj.quasiMeasurePreserving.ae
    (finiteTiltDensity_nonnegative_ae (fun a : Fin n × Fin k => P.law a.1) (fun a => g a.1) (fun a => hb a.1) hNeg)
  have hpI : Integrable p μ := hProj.integrable_comp_of_integrable
    (finiteTiltDensity_integrable (fun a : Fin n × Fin k => P.law a.1) (fun a => g a.1) (fun a => hg a.1) (fun a => hb a.1) t)
  have hqI : Integrable q μ := hProj.integrable_comp_of_integrable
    (finiteTiltDensity_integrable (fun a : Fin n × Fin k => P.law a.1) (fun a => g a.1) (fun a => hg a.1) (fun a => hb a.1) (-t))
  have hμp : μp=μ.withDensity (fun d => ENNReal.ofReal (p d)) := by
    dsimp only [μp,μ,p]
    rw [Instance.trainingCoordinateLaw_tiltDensity P g hg hb hm k ht]
    exact prod_withDensity_left (measurable_trainingTiltDensity g hg k t).ennreal_ofReal
  have hμm : μm=μ.withDensity (fun d => ENNReal.ofReal (q d)) := by
    dsimp only [μm,μ,q]
    rw [Instance.trainingCoordinateLaw_tiltDensity P g hg hb hm k hNeg]
    exact prod_withDensity_left (measurable_trainingTiltDensity g hg k (-t)).ennreal_ofReal
  have hF : ∀ᵐ d ∂μ,‖f d‖≤B := Filter.Eventually.of_forall (fun d => by simpa only [Real.norm_eq_abs] using hBound d)
  have hF2 : ∀ᵐ d ∂μ,‖(f d)^2‖≤B^2 := Filter.Eventually.of_forall (fun d => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hSq := pow_le_pow_left₀ (abs_nonneg (f d)) (hBound d) 2
    simpa only [sq_abs] using hSq)
  have hpF : Integrable (fun d => p d*f d) μ := hpI.mul_bdd hf.aestronglyMeasurable hF
  have hqF : Integrable (fun d => q d*f d) μ := hqI.mul_bdd hf.aestronglyMeasurable hF
  have hpF2 : Integrable (fun d => p d*(f d)^2) μ := hpI.mul_bdd (hf.pow_const 2).aestronglyMeasurable hF2
  have hqF2 : Integrable (fun d => q d*(f d)^2) μ := hqI.mul_bdd (hf.pow_const 2).aestronglyMeasurable hF2
  have hMix : Integrable (fun d => (p d+q d)*(f d)^2) μ := by
    apply (hpF2.add hqF2).congr
    exact Filter.Eventually.of_forall (fun d => by dsimp only [Pi.add_apply]; ring)
  have hP1 : (∫ d,f d ∂μp)=∫ d,p d*f d ∂μ := by rw [hμp]; exact integral_realDensity μ p f hp hp0
  have hM1 : (∫ d,f d ∂μm)=∫ d,q d*f d ∂μ := by rw [hμm]; exact integral_realDensity μ q f hq hq0
  have hP2 : (∫ d,(f d)^2 ∂μp)=∫ d,p d*(f d)^2 ∂μ := by rw [hμp]; exact integral_realDensity μ p _ hp hp0
  have hM2 : (∫ d,(f d)^2 ∂μm)=∫ d,q d*(f d)^2 ∂μ := by rw [hμm]; exact integral_realDensity μ q _ hq hq0
  have hSigned : (∫ d,f d*(p d-q d)/2 ∂μ)=((∫ d,f d ∂μp)-(∫ d,f d ∂μm))/2 := by
    rw [hP1,hM1,← integral_sub hpF hqF,← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun d => by ring)
  have hSecond : (∫ d,(p d+q d)*(f d)^2 ∂μ)=(∫ d,(f d)^2 ∂μp)+(∫ d,(f d)^2 ∂μm) := by
    rw [hP2,hM2,← integral_add hpF2 hqF2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun d => by ring)
  have hHellinger : (∫ d,(Real.sqrt (p d)-Real.sqrt (q d))^2 ∂μ)=trainingTiltHellingerSquared P g k t := by
    simpa only [μ,p,q,trainingTiltHellingerSquared,productTiltHellingerSquared,trainingTiltDensity,Instance.trainingCoordinateLaw,probReal_univ,one_smul] using
      integral_fun_fst (μ := P.trainingCoordinateLaw k) (ν := ν)
        (fun a => (Real.sqrt (trainingTiltDensity g k t a)-Real.sqrt (trainingTiltDensity g k (-t) a))^2)
  have h := hellinger_signed_integral_le μ p q f hp hq hf hp0 hq0 hpI hqI hMix
  rw [hSigned,hSecond,hHellinger] at h
  exact h

end ProphetSecretary.Probability
