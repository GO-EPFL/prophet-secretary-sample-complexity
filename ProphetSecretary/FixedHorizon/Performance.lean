import ProphetSecretary.Model.FirstMomentLayercake
import ProphetSecretary.FixedHorizon.TrialEstimates
import ProphetSecretary.FixedHorizon.UniformCost
import ProphetSecretary.FixedHorizon.PilotMargin

/-! # Quantitative performance of a selected policy on the bounded instance -/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

def regretFactor (lo : ℝ) := 6*empiricalCandidateRegretConstant (lo/2) (1/2)
def movementFactor (lo : ℝ) := 128/lo^3
def signedFactor (lo : ℝ) := targetSignedErrorMeanConstant lo (1/4)
def varianceFactor (lo : ℝ) := targetSignedErrorSecondMomentConstant lo

def risk (lo S m p d : ℝ) :=
  regretFactor lo*S*(1+S)/m + p*(movementFactor lo*S*(1+S)*d^2)+22*(1/m)

def CostControl (lo μ S₀ D K L δ C : ℝ) : Prop :=
  L+δ+50 ≤ C ∧ ∀ (S mode m p d shift g : ℝ),
    0 ≤ S → 0 ≤ mode → 0 < m → 0 ≤ p → 0 ≤ g → g ≤ 1 →
    let r := risk lo S m p d
    r+((1+signedFactor lo*(1+S*(1+S)))/4+D*mode*(4+2*varianceFactor lo)/μ)/m ≤
      C*(1+S*(1+S)+mode)/m+C*p*S*(1+S)*d^2 ∧
    (S ≤ S₀ → 3*g+2*r+2*(δ/m)+K*(8*(g^2+varianceFactor lo/m+2/m+shift^2+2/m)) ≤
      C*(g+1/m+p*d^2+shift^2))

lemma signedFactor_nonneg {lo : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4) :
    0 ≤ signedFactor lo := by
  have h := empiricalCandidateRegretConstant_positive hlo hl
  unfold signedFactor targetSignedErrorMeanConstant fixedReferenceRatioMeanConstant
  positivity

lemma cost_control_exists {lo μ S₀ D K L δ : ℝ} (hlo : 0 < lo) (hl : lo ≤ 1/4)
    (hμ : 0 < μ) (hS : 0 ≤ S₀) (hD : 0 < D) (hK : 0 < K) (hL : 0 < L) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ CostControl lo μ S₀ D K L δ C := by
  have hr := empiricalCandidateRegretConstant_positive (half_pos hlo) (by linarith : lo/2 ≤ 1/2)
  exact uniform_cost hμ hS (show 0 ≤ regretFactor lo by unfold regretFactor; positivity)
    (show 0 ≤ movementFactor lo by unfold movementFactor; positivity)
    (signedFactor_nonneg hlo hl)
    (show 0 ≤ varianceFactor lo by unfold varianceFactor targetSignedErrorSecondMomentConstant; positivity)
    hD.le hK.le hL.le hδ

def ScaleConclusion (m n : ℕ) (lo μ κ S₀ η C c d p shift a : ℝ) : Prop :=
  ∀ S L g F G R Q : ℝ, 0 ≤ S → S ≤ L → L ≤ 2*Real.log (m:ℝ) → 0 ≤ g → 0 ≤ F →
    (S₀ < S → η/(1+L) ≤ F) → (S₀ < S → η/(1+L) ≤ g) →
    (μ/4*F + lo*shift - C*(1+S*(1+S)+(if S≤S₀ then 1 else 1+L))/m -
      C*p*S*(1+S)*d^2 ≤ R) →
    (S ≤ S₀ → G ≤ C*(g+1/m+p*d^2+shift^2)) →
    ((lo/400)*g-shift-C/m ≤ Q) →
    (S ≤ S₀ → G ≤ κ*d^2/2 → (lo/400)*g-shift-C/m+p*(c*d/root n) ≤ Q) →
    a/n ≤ R ∧ a/n ≤ Q

variable {n m : ℕ} [NeZero m] {Seed : Type} [MeasurableSpace Seed]

def Response (lo S₀ μ κ s M c d : ℝ) (P : Instance n) (ν : Measure Seed) (m : ℕ)
    [NeZero m] : Prop :=
  ∀ Z : Reservoir n m × Seed → ℝ, Measurable Z → (∀ x,Z x ∈ Icc lo (1/4:ℝ)) →
    P.totalFirstMoment ≤ S₀ → μ ≤ P.expectedMaximum →
    1/2 ≤ ((P.reservoirLaw m).prod ν).real (acceptedGap P Z κ d) →
    ∀ i, c*d/root n ≤ ∫ x,frozenGain P i Z d s (8*M*root n) x ∂(P.reservoirLaw m).prod ν

set_option maxHeartbeats 1200000 in
theorem numerical_margin (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (hc : ∀ i,∀ᵐ x ∂P.law i,x ≤ 1) (hM : P.expectedMaximum ≤ 1/64)
    (hcount : P.positiveCount ≤ 2*Real.log (m:ℝ))
    {μ lo κ s M c S₀ η D K L δ C d p shift a : ℝ}
    (hμ : 0 < μ) (hmin : μ ≤ P.expectedMaximum)
    (hlo : 0 < lo) (hl : lo ≤ 1/4) (hκ : 0 < κ) (hD : 0 < D) (hK : 0 < K)
    (hd : 0 < d) (hd' : d ≤ lo/8) (hwidth : 8 ≤ 8*M*root n) (hp : 0 ≤ p) (hs : 0 ≤ shift)
    (hcost : CostControl lo μ S₀ D K L δ C)
    (hscale : ScaleConclusion m n lo μ κ S₀ η C c d p shift a)
    (hresp : Response lo S₀ μ κ s M c d P ν m)
    (hleft : lo ≤ μ/2*normalizedScalarGap P (normalizedCoefficient lo))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Icc lo (1/4:ℝ))
    (hgeom : ∀ z ∈ Icc lo (1/4:ℝ), (z-z₀)^2 ≤
      D*(if P.totalFirstMoment≤S₀ then 1 else 1+P.positiveCount)*
        normalizedScalarGap P (normalizedCoefficient z))
    (hfloor : S₀<P.totalFirstMoment → ∀ z ∈ Icc lo (1/4:ℝ),
      η/(1+P.positiveCount) < normalizedScalarGap P (normalizedCoefficient z))
    (hlocal : P.totalFirstMoment ≤ S₀ → ∀ z ∈ Icc lo (1/4:ℝ), ∀ y ∈ Icc lo (1/4:ℝ),
      (y-z)^2 ≤ K*(scalarGap P 1 z+scalarGap P 1 y))
    {Z R T ρ W B e q : Reservoir n m × Seed → ℝ} {H : ℝ}
    (hdata : CalibrationData P ((P.reservoirLaw m).prod ν) Z R T ρ W B e lo shift
      (δ/m) m (signedFactor lo*(1+P.totalFirstMoment*(1+P.totalFirstMoment))) (varianceFactor lo) H)
    (hH : optimalCompetitiveRatio+(lo/400)*(P.intervalScalarRatio lo (1/4)-optimalCompetitiveRatio)
      - L/m-2/m ≤ H)
    (hr : (∫ x, loss P Z R T x ∂(P.reservoirLaw m).prod ν) ≤ risk lo P.totalFirstMoment m p d)
    (i : Fin n) (hq : Integrable q ((P.reservoirLaw m).prod ν))
    (hreach : ∀ᵐ x ∂(P.reservoirLaw m).prod ν,
      T x+p*frozenGain P i Z d s (8*M*root n) x-18/m-2*B x ≤ q x) :
    optimalCompetitiveRatio*P.expectedMaximum+a/n ≤ ∫ x,R x ∂(P.reservoirLaw m).prod ν ∧
      optimalCompetitiveRatio+a/n ≤ ∫ x,q x ∂(P.reservoirLaw m).prod ν := by
  letI := P.reservoirLaw_probability m
  let O := (P.reservoirLaw m).prod ν
  let F := ∫ x,gap P Z x ∂O
  let G := ∫ x,scalarGap P 1 (Z x) ∂O
  let g := P.intervalScalarRatio lo (1/4)-optimalCompetitiveRatio
  let mode := if P.totalFirstMoment ≤ S₀ then 1 else 1+P.positiveCount
  have hP := P.integrable_maximum_of_bounded hc
  have hS := P.totalFirstMoment_nonnegative
  have hL : 0 ≤ P.positiveCount := P.tailCount_nonnegative 0
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hmode : 0 < mode := by unfold mode; split <;> positivity
  have hratio := P.intervalScalarRatio_bounds hP hlo hl
  have hg : 0 ≤ g := sub_nonneg.mpr hratio.1
  have hg1 : g ≤ 1 := by unfold g; linarith only [hratio.2,optimalCompetitiveRatio_nonnegative]
  have hnorm (x) : normalizedCoefficient (Z x) ∈ Icc (0:ℝ) 1 := by
    have h := normalizedCoefficient_mem ⟨hlo.le.trans (hdata.range x).1,(hdata.range x).2⟩
    exact ⟨(by norm_num : (0:ℝ) ≤ 4/5).trans h.1,h.2⟩
  have hF : 0 ≤ F := integral_nonneg (fun x => normalizedScalarGap_nonnegative P hP (hnorm x))
  have hfar (hb : S₀ < P.totalFirstMoment) : η/(1+P.positiveCount) ≤ F := by
    have hi : Integrable (gap P Z) O :=
      P.integrable_normalizedGap_of_weight hc O (W:=fun x => normalizedCoefficient (Z x))
        (measurable_const.div (measurable_const.add hdata.selected)) hnorm
    have h := integral_mono (integrable_const (η/(1+P.positiveCount))) hi
      (fun x => (hfloor hb _ (hdata.range x)).le)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hcg := hcost.2 P.totalFirstMoment mode m p d shift g hS hmode.le hm hp hg hg1
  have hA := signedFactor_nonneg hlo hl
  have hu := hdata.surplus hc hlo hμ hM hmin hs hm (by positivity) (mul_pos hD hmode) hleft hz₀ hgeom hr
  have hR : μ/4*F+lo*shift-C*(1+P.totalFirstMoment*(1+P.totalFirstMoment)+mode)/m-
      C*p*P.totalFirstMoment*(1+P.totalFirstMoment)*d^2 ≤
      (∫ x,R x ∂O)-optimalCompetitiveRatio*P.expectedMaximum := by
    linarith only [hu,hcg.1]
  have hG (hsmall : P.totalFirstMoment ≤ S₀) : G ≤ C*(g+1/m+p*d^2+shift^2) :=
    (hdata.localize hc hlo hl hM hK (hlocal hsmall) hr).trans (hcg.2 hsmall)
  have hdz (x) : d ≤ Z x := by linarith only [hd',hlo,(hdata.range x).1]
  have hi := frozenGain_integrable P i hdata.selected hd.le hdz s (8*M*root n) O
  have hq' := hdata.reach_bound hl hi hq hreach
  let gain := ∫ x,frozenGain P i Z d s (8*M*root n) x ∂O
  have hn : 0 ≤ gain := by
    apply integral_nonneg
    intro x
    exact sub_nonneg.mpr (hybrid_reach_nonnegative P _ (totalEmpiricalInstance_integrable x.1)
      i hd.le (hdz x) hwidth)
  have hQ : (lo/400)*g-shift-C/m+p*gain ≤ (∫ x,q x ∂O)-optimalCompetitiveRatio := by
    have hle := div_le_div_of_nonneg_right hcost.1 hm.le
    unfold gain g O
    simp only [div_eq_mul_inv] at hH hle hq' ⊢
    linarith only [hH,hle,hq',show 0 ≤ (m:ℝ)⁻¹ by positivity]
  have hQ' (hsmall : P.totalFirstMoment ≤ S₀) (havg : G ≤ κ*d^2/2) :
      (lo/400)*g-shift-C/m+p*(c*d/root n) ≤ (∫ x,q x ∂O)-optimalCompetitiveRatio := by
    have hprob := selection_probability P hc O hlo hκ hd hdata.selected hdata.range havg
    have hgain := hresp Z hdata.selected hdata.range hsmall hmin hprob i
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgain hp)).trans hQ
  have hfinal := hscale P.totalFirstMoment P.positiveCount g F G _ _ hS
    (P.totalFirstMoment_le_positiveCount hc) hcount hg hF hfar
    (fun h => far_ratio_floor P hP hM hlo hl (hfloor h)) hR hG
    ((le_add_of_nonneg_right (mul_nonneg hp hn)).trans hQ) hQ'
  exact ⟨by linarith only [hfinal.1],by linarith only [hfinal.2]⟩

end
end ProphetSecretary.FixedHorizon
