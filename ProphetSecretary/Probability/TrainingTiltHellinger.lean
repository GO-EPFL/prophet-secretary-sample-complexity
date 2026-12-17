import ProphetSecretary.Probability.FiniteTiltDensityLaw
import ProphetSecretary.Probability.WideLikelihoodPath
import ProphetSecretary.Model.TrainingCoordinates

/-!
# Hellinger information in the complete training array

There are exactly `k` independent columns for each original marginal.
The tilted array has the actual product likelihood density relative to
the base array. Its squared Hellinger distance is at most `2 k t² I`,
independently of the number of distributions. Adaptive requests are
subsequently answered from this complete reservoir.
-/

open MeasureTheory Set
open scoped BigOperators
namespace ProphetSecretary.Probability
open ProphetSecretary.Model
variable {n : ℕ}

noncomputable def trainingTiltDensity (h : Fin n → ℝ → ℝ) (k : ℕ) (t : ℝ)
    (a : (Fin n × Fin k) → ℝ) : ℝ := finiteTiltDensity (fun q => h q.1) t a

noncomputable def trainingTiltHellingerSquared (P : Instance n) (h : Fin n → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  productTiltHellingerSquared (fun q : Fin n × Fin k => P.law q.1) (fun q => h q.1) t

lemma Instance.trainingCoordinateLaw_likelihoodWidePath (P : Instance n)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂P.law i,|h i x|≤1)
    (hm : ∀ i,(∫ x,h i x ∂P.law i)=0) (k : ℕ) {t : ℝ} (ht : |t|≤1/4) :
    (P.likelihoodWidePath h hh hb hm t).trainingCoordinateLaw k=
      finiteTiltLaw (fun q : Fin n × Fin k => P.law q.1) (fun q => h q.1) t := by
  rw [P.likelihoodWidePath_of_mem h hh hb hm (ht.trans (by norm_num : (1/4:ℝ)≤1/2))]
  rfl

/-- The two training densities are those of the actual tilted marginal
sample laws, rather than an auxiliary statistical experiment. -/
theorem Instance.trainingCoordinateLaw_tiltDensity (P : Instance n)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂P.law i,|h i x|≤1)
    (hm : ∀ i,(∫ x,h i x ∂P.law i)=0) (k : ℕ) {t : ℝ} (ht : |t|≤1/4) :
    (P.likelihoodWidePath h hh hb hm t).trainingCoordinateLaw k=
      (P.trainingCoordinateLaw k).withDensity (fun a => ENNReal.ofReal (trainingTiltDensity h k t a)) := by
  rw [Instance.trainingCoordinateLaw_likelihoodWidePath P h hh hb hm k ht]
  exact finiteTiltLaw_eq_withDensity (fun q : Fin n × Fin k => P.law q.1) (fun q => h q.1)
    (fun q => hh q.1) (fun q => hb q.1) (fun q => hm q.1) ht

/-- Exact affinity formula in the two-distribution lower experiment. -/
theorem trainingTiltHellingerSquared_eq (P : Instance n)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂P.law i,|h i x|≤1)
    (hm : ∀ i,(∫ x,h i x ∂P.law i)=0) (k : ℕ) {t : ℝ} (ht : |t|≤1/4) :
    trainingTiltHellingerSquared P h k t=
      2*(1-∏ i,(tiltSquareRootAffinity (P.law i) (h i) t)^k) := by
  rw [trainingTiltHellingerSquared,productTiltHellingerSquared_eq
    (fun q : Fin n × Fin k => P.law q.1) (fun q => h q.1)
    (fun q => hh q.1) (fun q => hb q.1) (fun q => hm q.1) ht]
  simp only [Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The hard per-marginal budget appears as the exact factor `k`.
The assertion also includes zero samples. -/
theorem trainingTiltHellingerSquared_le (P : Instance n)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i)) (hb : ∀ i,∀ᵐ x ∂P.law i,|h i x|≤1)
    (hm : ∀ i,(∫ x,h i x ∂P.law i)=0) (k : ℕ) {t : ℝ} (ht : |t|≤1/4) :
    trainingTiltHellingerSquared P h k t≤2*(k:ℝ)*t^2*information P.law h := by
  have hBound := productTiltHellingerSquared_le (fun q : Fin n × Fin k => P.law q.1)
    (fun q => h q.1) (fun q => hh q.1) (fun q => hb q.1) (fun q => hm q.1) ht
  have hInfo : (∑ q : Fin n × Fin k,∫ x,(h q.1 x)^2 ∂P.law q.1)=(k:ℝ)*information P.law h := by
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.mul_sum]
    rfl
  rw [hInfo] at hBound
  change trainingTiltHellingerSquared P h k t≤_ at hBound
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hBound

end ProphetSecretary.Probability
