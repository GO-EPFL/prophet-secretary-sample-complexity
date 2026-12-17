import ProphetSecretary.Model.DurationStability
import ProphetSecretary.Probability.NormalizedScoreResponse
import ProphetSecretary.Probability.CauchySchwarz

/-!
# Stability of duration score expectations

A centered product score has second moment equal to the sum of marginal
second moments. Cauchy--Schwarz combines this identity with duration
stability on a common online trajectory. The score may use the full
value vector, including values arriving after stopping.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n : ℕ}

lemma RandomizedPolicy.memLp_realizedDuration (π : RandomizedPolicy n) (P : Instance n) :
    MemLp π.realizedDuration 2 (P.worldLaw π.seedLaw) := by
  apply MemLp.of_bound π.measurable_realizedDuration.aestronglyMeasurable 1
  filter_upwards [P.worldTime_mem_unitInterval π.seedLaw π.rule Finset.univ] with ω hω
  change π.realizedDuration ω∈Icc (0:ℝ) 1 at hω
  rw [Real.norm_eq_abs,abs_of_nonneg hω.1]
  exact hω.2

lemma bounded_completeScore {h : Fin n → ℝ → ℝ} (hb : ∀ i x,|h i x|≤1) (x : Fin n → ℝ) :
    |completeScore h x|≤(n:ℝ) := by
  calc
    _ ≤ ∑ i,|h i (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n,(1:ℝ) := Finset.sum_le_sum (fun i _ => hb i (x i))
    _ = (n:ℝ) := by simp

/-- Score stability for any two policies and a common product instance,
before invoking optimality or a regret bound. -/
theorem RandomizedPolicy.durationScore_difference_le (π ρ : RandomizedPolicy n) (P : Instance n)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i))
    (hb : ∀ i x,|h i x|≤1) (hm : ∀ i,(∫ x,h i x ∂P.law i)=0) :
    |π.expectedDurationScore P h-ρ.expectedDurationScore P h|≤
      Real.sqrt (information P.law h)*Real.sqrt (π.expectedDurationDifference ρ P) := by
  let μ := π.pairWorldLaw ρ P
  let Z : π.PairWorld ρ → ℝ := fun ω => completeScore h ω.1
  let T : π.PairWorld ρ → ℝ := fun ω => π.realizedDuration (π.pairWorldLeft ρ ω)
  let U : π.PairWorld ρ → ℝ := fun ω => ρ.realizedDuration (π.pairWorldRight ρ ω)
  have hZ : MemLp Z 2 μ := MemLp.of_bound
    ((measurable_completeScore hh).comp measurable_fst).aestronglyMeasurable n
    (Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using bounded_completeScore hb ω.1))
  have hT : MemLp T 2 μ := (π.memLp_realizedDuration P).comp_measurePreserving (π.pairWorldLeft_measurePreserving ρ P)
  have hU : MemLp U 2 μ := (ρ.memLp_realizedDuration P).comp_measurePreserving (π.pairWorldRight_measurePreserving ρ P)
  have hZT : Integrable (fun ω => Z ω*T ω) μ := hZ.integrable_mul hT
  have hZU : Integrable (fun ω => Z ω*U ω) μ := hZ.integrable_mul hU
  have hLeft : (∫ ω,Z ω*T ω ∂μ)=π.expectedDurationScore P h :=
    (π.pairWorldLeft_measurePreserving ρ P).hasLaw.integral_comp
      (((measurable_completeScore hh).comp measurable_fst).mul π.measurable_realizedDuration).aestronglyMeasurable
  have hRight : (∫ ω,Z ω*U ω ∂μ)=ρ.expectedDurationScore P h :=
    (π.pairWorldRight_measurePreserving ρ P).hasLaw.integral_comp
      (((measurable_completeScore hh).comp measurable_fst).mul ρ.measurable_realizedDuration).aestronglyMeasurable
  have hDiff : (∫ ω,Z ω*(T ω-U ω) ∂μ)=π.expectedDurationScore P h-ρ.expectedDurationScore P h := by
    simp_rw [mul_sub]
    rw [integral_sub hZT hZU,hLeft,hRight]
  have hZ2 : (∫ ω,(Z ω)^2 ∂μ)=information P.law h := by
    have hProj : MeasurePreserving (fun ω : π.PairWorld ρ => ω.1) μ P.valuesLaw := measurePreserving_fst
    exact (hProj.hasLaw.integral_comp ((measurable_completeScore hh).pow_const 2).aestronglyMeasurable).trans
      (completeScore_secondMoment P.law h hh (fun i => Eventually.of_forall (hb i)) hm)
  have hTU : ∀ᵐ ω ∂μ,|T ω-U ω|≤1 := by
    have ht := (π.pairWorldLeft_measurePreserving ρ P).quasiMeasurePreserving.ae
      (P.worldTime_mem_unitInterval π.seedLaw π.rule Finset.univ)
    have hu := (π.pairWorldRight_measurePreserving ρ P).quasiMeasurePreserving.ae
      (P.worldTime_mem_unitInterval ρ.seedLaw ρ.rule Finset.univ)
    filter_upwards [ht,hu] with ω ht hu
    change T ω∈Icc (0:ℝ) 1 at ht
    change U ω∈Icc (0:ℝ) 1 at hu
    exact abs_le.mpr ⟨by linarith only [ht.1,hu.2],by linarith only [ht.2,hu.1]⟩
  have hTU2 : (∫ ω,(T ω-U ω)^2 ∂μ)≤π.expectedDurationDifference ρ P := by
    apply integral_mono_ae (hT.sub hU).integrable_sq (π.integrable_pairDurationDifference ρ P)
    filter_upwards [hTU] with ω hω
    change (T ω-U ω)^2≤|T ω-U ω|
    have hab := abs_nonneg (T ω-U ω)
    nlinarith only [hω,hab,sq_abs (T ω-U ω)]
  have hCS := abs_integral_mul_le_sqrt_sq μ hZ (hT.sub hU)
  dsimp only [Pi.sub_apply] at hCS
  rw [hDiff,hZ2] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTU2) (Real.sqrt_nonneg _))

/-- Against an optimizer the score difference is of fourth-root order
in scalar regret, with the information and duration coefficient explicit. -/
theorem RandomizedPolicy.durationScore_regret_bound (π ρ : RandomizedPolicy n) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0<c)
    (hopt : ρ.scalarObjective P w c=optimalScalarValue P w c)
    (h : Fin n → ℝ → ℝ) (hh : ∀ i,Measurable (h i))
    (hb : ∀ i x,|h i x|≤1) (hm : ∀ i,(∫ x,h i x ∂P.law i)=0) :
    |π.expectedDurationScore P h-ρ.expectedDurationScore P h|≤
      Real.sqrt (information P.law h)*
        Real.sqrt (Real.sqrt (8*(optimalScalarValue P w c-π.scalarObjective P w c)/c)) :=
  (π.durationScore_difference_le ρ P h hh hb hm).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (π.duration_stability ρ P hP hw hc hopt)) (Real.sqrt_nonneg _))

end ProphetSecretary.Model
