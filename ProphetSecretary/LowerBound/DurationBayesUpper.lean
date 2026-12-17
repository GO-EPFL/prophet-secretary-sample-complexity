import ProphetSecretary.LowerBound.DurationExperimentConditioning
import ProphetSecretary.LowerBound.DurationExperimentControls
import ProphetSecretary.LowerBound.LikelihoodExperimentTaylor
import ProphetSecretary.Probability.ReservoirTiltTesting
import ProphetSecretary.Statistics.DurationBinaryAverage

/-!
# The actual learner's hidden-duration binary upper estimate

Each training outcome fixes an admissible policy before differentiation.
The same base-law statistic is tested under the two actual training laws.
Regret and response moments are then averaged under their equal mixture.
-/
open MeasureTheory Set Filter
open scoped Topology Classical
namespace ProphetSecretary.LowerBound
open ProphetSecretary.Model ProphetSecretary.Probability

/-- The finite two-law upper estimate in `thm:bayes`, with the hidden shift
applied only to the duration coefficient. -/
theorem likelihoodExperiment_duration_binary_with_regret
    (sizes : ℕ → ℕ) (P : ∀ j,Instance (sizes j)) {H I α : ℝ}
    (hH : 0≤H) (hI : 0≤I) (hα : 0<α) (hCap : ∀ j i,∀ᵐ x ∂(P j).law i,x≤H)
    (g : ∀ j,Fin (sizes j) → ℝ → ℝ) (hg : ∀ j i,Measurable (g j i))
    (hb : ∀ j i x,|g j i x|≤1) (hm : ∀ j i,(∫ x,g j i x ∂(P j).law i)=0)
    (w : ℕ → ℝ) (hw : ∀ j,w j∈Icc α (1-α)) (hInfo : ∀ j,information (P j).law (g j)≤I)
    (j : ℕ) {k : ℕ} (L : Learner (sizes j) k) (πopt : RandomizedPolicy (sizes j))
    (hOpt : πopt.scalarObjective (P j) (w j) (1-w j)=optimalScalarValue (P j) (w j) (1-w j))
    {v t b : ℝ} (hv : 0≤v) (ht0 : 0≤t) (ht : t≤1/4)
    (hResponse : b≤deriv ((likelihoodExperiment sizes P g hg
      (fun j i => Filter.Eventually.of_forall (hb j i)) hm w).durationExcess j πopt) 0) :
    let E := likelihoodExperiment sizes P g hg (fun j i => Filter.Eventually.of_forall (hb j i)) hm w
    let A := (2*H+1)*Real.sqrt I
    let KB := 8/α
    let D := Real.sqrt I*Real.sqrt (Real.sqrt KB)
    let Ktest := 2*(A^2+v^2*KB)
    let CA := 4*(H+1)*I
    let CB := 2*I
    let μp := ((E.law j t).reservoirLaw k).prod L.seedLaw
    let μm := ((E.law j (-t)).reservoirLaw k).prod L.seedLaw
    (E.trainedDurationShiftedExcess j L t v+E.trainedDurationShiftedExcess j L (-t) (-v))/2 +
      (∫ d, E.scalarRegret j (L.frozenRandomizedPolicy d.1 d.2) ∂binaryMixture μp μm) / 4 ≤
      E.baseWeightGap j πopt 0-v*b*t+((v*D)^(4/3:ℝ))*t^(4/3:ℝ)+
        (CA+v*CB+1/2+Ktest*(k:ℝ)*I)*t^2 := by
  let hba : ∀ j i,∀ᵐ x ∂(P j).law i,|g j i x|≤1 := fun j i => Filter.Eventually.of_forall (hb j i)
  let E := likelihoodExperiment sizes P g hg hba hm w
  let Data := Reservoir (sizes j) k × L.Seed
  let μp : Measure Data := ((E.law j t).reservoirLaw k).prod L.seedLaw
  let μm : Measure Data := ((E.law j (-t)).reservoirLaw k).prod L.seedLaw
  haveI hSeed : IsProbabilityMeasure L.seedLaw := L.probability
  haveI hRowsPlus : IsProbabilityMeasure ((E.law j t).reservoirLaw k) := Instance.reservoirLaw_probability _ k
  haveI hRowsMinus : IsProbabilityMeasure ((E.law j (-t)).reservoirLaw k) := Instance.reservoirLaw_probability _ k
  haveI : IsProbabilityMeasure μp := by
    constructor
    change (((E.law j t).reservoirLaw k).prod L.seedLaw) Set.univ=1
    rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,measure_univ,one_mul]
  haveI : IsProbabilityMeasure μm := by
    constructor
    change (((E.law j (-t)).reservoirLaw k).prod L.seedLaw) Set.univ=1
    rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,measure_univ,one_mul]
  let π : Data → RandomizedPolicy (sizes j) := fun d => L.frozenRandomizedPolicy d.1 d.2
  let Ap := fun d => E.baseWeightGap j (π d) t
  let Am := fun d => E.baseWeightGap j (π d) (-t)
  let Bp := fun d => E.durationExcess j (π d) t
  let Bm := fun d => E.durationExcess j (π d) (-t)
  let B0 := fun d => E.durationExcess j (π d) 0
  let DA := fun d => deriv (E.baseWeightGap j (π d)) 0
  let DB := fun d => deriv (E.durationExcess j (π d)) 0
  let r := fun d => E.scalarRegret j (π d)
  let δ := E.baseWeightGap j πopt 0
  let Bstar := E.durationExcess j πopt 0
  let DBstar := deriv (E.durationExcess j πopt) 0
  let A := (2*H+1)*Real.sqrt I
  let KB := 8/α
  let D := Real.sqrt I*Real.sqrt (Real.sqrt KB)
  let CA := 4*(H+1)*I
  let CB := 2*I
  let ζ := Real.sqrt (trainingTiltHellingerSquared (P j) (g j) k t)
  have hA0 : 0≤A := by dsimp only [A]; positivity
  have hKB0 : 0≤KB := by dsimp only [KB]; positivity
  have hD0 : 0≤D := by dsimp only [D]; positivity
  have hw01 (l : ℕ) : w l∈Icc (0:ℝ) 1 :=
    ⟨hα.le.trans (hw l).1,by linarith only [(hw l).2,hα]⟩
  have hZero : E.law j 0=P j := likelihoodExperiment_law_zero sizes P g hg hba hm w j
  have hCap0 : ∀ i,∀ᵐ x ∂(E.law j 0).law i,x≤H := by rw [hZero]; exact hCap j
  have hP0 : Integrable Instance.maximum (E.law j 0).valuesLaw := (E.law j 0).integrable_maximum_of_bounded hCap0
  have hPθ (θ : ℝ) : Integrable Instance.maximum (E.law j θ).valuesLaw :=
    (E.law j θ).integrable_maximum_of_bounded ((P j).likelihoodWidePath_bounded (g j) (hg j) (hba j) (hm j) θ (hCap j))
  have hOptE : πopt.scalarObjective (E.law j 0) (E.weight j) (1-E.weight j)=
      optimalScalarValue (E.law j 0) (E.weight j) (1-E.weight j) := by rw [hZero]; exact hOpt
  have htAbs : |t|≤1/4 := by rwa [abs_of_nonneg ht0]
  have hNegAbs : |-t|≤1/4 := by simpa only [abs_neg] using htAbs
  have hTaylorA (ρ : RandomizedPolicy (sizes j)) (θ : ℝ) (hθ : |θ|≤1/4) :
      |E.baseWeightGap j ρ θ-E.baseWeightGap j ρ 0-θ*deriv (E.baseWeightGap j ρ) 0|≤CA*θ^2 :=
    (likelihoodExperiment_taylor sizes P hH hI hCap g hg hba hm w hw01 hInfo j ρ θ hθ).1
  have hTaylorB (ρ : RandomizedPolicy (sizes j)) (θ : ℝ) (hθ : |θ|≤1/4) :
      |E.durationExcess j ρ θ-E.durationExcess j ρ 0-θ*deriv (E.durationExcess j ρ) 0|≤CB*θ^2 :=
    by
      have h := likelihoodExperiment_durationExcess_taylor sizes P hH hCap g hg hba hm w hInfo j ρ hθ
      change |E.durationExcess j ρ θ-E.durationExcess j ρ 0-θ*deriv (E.durationExcess j ρ) 0|≤2*θ^2*I at h
      have he : 2*θ^2*I=CB*θ^2 := by dsimp only [CB]; ring
      exact h.trans_eq he
  have hB0M : Measurable B0 := E.measurable_frozenDurationExcess j L 0
  have hrM : Measurable r := E.measurable_frozenScalarRegret j L hP0
  have hDAM : Measurable DA := E.measurable_frozenGapResponse j L (ρ:=1/4) (C:=CA)
    (by norm_num) (fun θ _ => hPθ θ) (fun ρ θ hθ => hTaylorA ρ θ (by simpa only [abs_of_nonneg hθ.1] using hθ.2))
  have hDBM : Measurable DB := E.measurable_frozenDurationResponse j L (ρ:=1/4) (C:=CB)
    (by norm_num) (fun ρ θ hθ => hTaylorB ρ θ (by simpa only [abs_of_nonneg hθ.1] using hθ.2))
  have hControls (d : Data) : |DA d|≤A ∧ (B0 d-Bstar)^2≤KB*r d ∧
      |DB d-DBstar|≤D*Real.sqrt (Real.sqrt (r d)) :=
    likelihoodExperiment_duration_controls sizes P hH hα hCap g hg hb hm w hw hInfo j (π d) πopt hOpt
  have hrRange (d : Data) : r d∈Icc (0:ℝ) (H+1) := E.scalarRegret_mem_interval j (π d) hH hCap0 (hw01 j)
  have hDBBound (d : Data) : |DB d|≤|DBstar|+D*Real.sqrt (Real.sqrt (H+1)) := by
    calc
      |DB d|≤|DB d-DBstar|+|DBstar| := by simpa only [sub_add_cancel] using abs_add_le (DB d-DBstar) DBstar
      _≤D*Real.sqrt (Real.sqrt (r d))+|DBstar| := by
        have h := (hControls d).2.2
        linarith only [h]
      _≤D*Real.sqrt (Real.sqrt (H+1))+|DBstar| := by
        have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hrRange d).2)) hD0
        linarith only [h]
      _=_ := add_comm _ _
  have hDBI (ξ : Measure Data) [IsProbabilityMeasure ξ] : Integrable DB ξ :=
    Integrable.of_bound hDBM.aestronglyMeasurable _ (Filter.Eventually.of_forall fun d => by
      simpa only [Real.norm_eq_abs] using hDBBound d)
  have hDBLower (d : Data) : b-D*Real.sqrt (Real.sqrt (r d))≤DB d := by
    have h := (abs_le.mp (hControls d).2.2).1
    change b≤DBstar at hResponse
    linarith only [h,hResponse]
  have hBGapBound (d : Data) : |B0 d-Bstar|≤Real.sqrt (KB*(H+1)) := by
    have hSq : (B0 d-Bstar)^2≤KB*(H+1) := (hControls d).2.1.trans
      (mul_le_mul_of_nonneg_left (hrRange d).2 hKB0)
    apply (Real.le_sqrt (abs_nonneg _) (by positivity : 0≤KB*(H+1))).mpr
    simpa only [sq_abs] using hSq
  let f := fun d => t*DA d-v*(B0 d-Bstar)
  have hfM : Measurable f := (measurable_const.mul hDAM).sub (measurable_const.mul (hB0M.sub_const Bstar))
  have hfBound (d : Data) : |f d|≤t*A+v*Real.sqrt (KB*(H+1)) := by
    calc
      |f d|≤|t*DA d|+|v*(B0 d-Bstar)| := abs_sub _ _
      _=t*|DA d|+v*|B0 d-Bstar| := by rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg hv]
      _≤t*A+v*Real.sqrt (KB*(H+1)) := add_le_add (mul_le_mul_of_nonneg_left (hControls d).1 ht0)
        (mul_le_mul_of_nonneg_left (hBGapBound d) hv)
  have hTesting := reservoirTilt_testing_le (P j) L.seedLaw (g j) (hg j) (hba j) (hm j) htAbs f hfM hfBound
  have hHell0 : 0≤trainingTiltHellingerSquared (P j) (g j) k t := integral_nonneg fun _ => sq_nonneg _
  have hTraining : ζ^2≤2*(k:ℝ)*t^2*I := by
    rw [show ζ^2=trainingTiltHellingerSquared (P j) (g j) k t from Real.sq_sqrt hHell0]
    exact (trainingTiltHellingerSquared_le (P j) (g j) (hg j) (hba j) (hm j) k htAbs).trans
      (mul_le_mul_of_nonneg_left (hInfo j) (by positivity))
  have hBase (d : Data) : E.baseWeightGap j (π d) 0=δ-r d :=
    E.baseWeightGap_eq_optimum_sub_regret j (π d) πopt hOptE
  have hAp (d : Data) : Ap d≤δ-r d+t*DA d+CA*t^2 := by
    have h := (abs_le.mp (hTaylorA (π d) t htAbs)).2
    rw [hBase d] at h
    change Ap d-(δ-r d)-t*DA d≤CA*t^2 at h
    linarith only [h]
  have hAm (d : Data) : Am d≤δ-r d-t*DA d+CA*t^2 := by
    have h := (abs_le.mp (hTaylorA (π d) (-t) hNegAbs)).2
    rw [hBase d] at h
    change Am d-(δ-r d)-(-t)*DA d≤CA*(-t)^2 at h
    nlinarith only [h]
  have hBp (d : Data) : B0 d+t*DB d-CB*t^2≤Bp d := by
    have h := (abs_le.mp (hTaylorB (π d) t htAbs)).1
    change -(CB*t^2)≤Bp d-B0 d-t*DB d at h
    linarith only [h]
  have hBm (d : Data) : Bm d≤B0 d-t*DB d+CB*t^2 := by
    have h := (abs_le.mp (hTaylorB (π d) (-t) hNegAbs)).2
    change Bm d-B0 d-(-t)*DB d≤CB*(-t)^2 at h
    nlinarith only [h]
  have hUpper := ProphetSecretary.Statistics.duration_binary_average_with_regret μp μm Ap Am Bp Bm B0 DA DB r
    (E.integrable_frozenBaseWeightGap j L t (hPθ t) μp)
    (E.integrable_frozenBaseWeightGap j L (-t) (hPθ (-t)) μm)
    (E.integrable_frozenDurationExcess j L t μp) (E.integrable_frozenDurationExcess j L (-t) μm)
    (E.integrable_frozenDurationExcess j L 0 μp) (E.integrable_frozenDurationExcess j L 0 μm)
    (hDBI μp) (hDBI μm) hB0M hDAM hrM k hA0 hKB0 hD0 hv ht0 (Real.sqrt_nonneg _)
    hrRange (fun d => (hControls d).1) (fun d => (hControls d).2.1) hDBLower hAp hAm hBp hBm hTesting hTraining
  have hPlus : (∫ d,Ap d-v*Bp d ∂μp)=E.trainedDurationShiftedExcess j L t v := by
    rw [← E.integral_actualDurationShiftedExcess j L t v (hPθ t)]
    apply integral_congr_ae
    exact Eventually.of_forall fun d => (E.durationShiftedExcess_eq j (π d) t v (hPθ t)).symm
  have hMinus : (∫ d,Am d+v*Bm d ∂μm)=E.trainedDurationShiftedExcess j L (-t) (-v) := by
    rw [← E.integral_actualDurationShiftedExcess j L (-t) (-v) (hPθ (-t))]
    apply integral_congr_ae
    exact Eventually.of_forall fun d => by
      change E.baseWeightGap j (π d) (-t)+v*E.durationExcess j (π d) (-t)=E.durationShiftedExcess j (π d) (-t) (-v)
      simpa only [neg_mul,sub_neg_eq_add] using (E.durationShiftedExcess_eq j (π d) (-t) (-v) (hPθ (-t))).symm
  rw [hPlus,hMinus] at hUpper
  exact hUpper

end ProphetSecretary.LowerBound
