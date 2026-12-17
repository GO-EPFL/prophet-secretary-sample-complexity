import ProphetSecretary.Model.ScalarQuadraticSupport
import ProphetSecretary.Model.ScalarSlopeStability
import ProphetSecretary.Model.ContinuationODE

/-!
# The value as a function of the duration coefficient

The canonical policy's duration is the derivative of the optimized value.
Normalization to the unit coefficient interval preserves the actual policy
objective and gives quantitative two-coefficient comparisons.
-/
open MeasureTheory Set
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.durationCoefficient_hasDerivAt (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0<c) :
    HasDerivAt (fun d => optimalScalarValue P w d)
      ((P.valuePolicy hP hw.le hc.le).expectedDuration P) c := by
  have h := remainingScalarValue_hasDerivAt P hP hw (c := 1) zero_le_one hc
  change HasDerivAt (fun d => optimalScalarValue P w (1*d))
    (1*(P.valuePolicy hP hw.le (mul_nonneg zero_le_one hc.le)).expectedDuration P) c at h
  simpa only [one_mul] using h

lemma Instance.durationCoefficient_deriv_eq (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0<c) :
    deriv (fun d => optimalScalarValue P w d) c=
      (P.valuePolicy hP hw.le hc.le).expectedDuration P :=
  (P.durationCoefficient_hasDerivAt hP hw hc).deriv

lemma Instance.durationCoefficient_normalization (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hw : 0<w) (hc : 0<c) :
    optimalScalarValue P w c=(w+c)*optimalScalarValue P (w/(w+c)) (1-w/(w+c)) := by
  have hsum : 0<w+c := add_pos hw hc
  have hc' : 0≤1-w/(w+c) := by
    apply sub_nonneg.mpr
    exact (div_le_one hsum).mpr (by linarith only [hc])
  have h := optimalScalarValue_smul P hP hsum.le (div_nonneg hw.le hsum.le) hc'
  rw [mul_div_cancel₀ _ hsum.ne'] at h
  have he : (w+c)*(1-w/(w+c))=c := by field_simp; ring
  rw [he] at h
  exact h

lemma RandomizedPolicy.durationCoefficient_normalization (π : RandomizedPolicy n)
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw) {w c : ℝ} (hsum : w+c≠0) :
    π.scalarObjective P w c=(w+c)*π.scalarObjective P (w/(w+c)) (1-w/(w+c)) := by
  rw [π.scalarObjective_eq P hP,π.scalarObjective_eq P hP]
  field_simp
  ring

lemma RandomizedPolicy.durationRegret_normalized_bound (π : RandomizedPolicy n)
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {w c d a b : ℝ} (hw : 0<w) (hc : 0<c) (hd : 0<d)
    (hopt : π.scalarObjective P w c=optimalScalarValue P w c)
    (ha : 0<a) (hb : b<1) (hcMem : w/(w+c)∈Icc a b) (hdMem : w/(w+d)∈Icc a b) :
    optimalScalarValue P w d-π.scalarObjective P w d≤
      (w+d)*(1/(a^2*(1-b)))*(w/(w+d)-w/(w+c))^2/2 := by
  let x := w/(w+c)
  let y := w/(w+d)
  have hsc : 0<w+c := add_pos hw hc
  have hsd : 0<w+d := add_pos hw hd
  have hNorm : π.scalarObjective P x (1-x)=optimalScalarValue P x (1-x) := by
    have he := π.durationCoefficient_normalization P hP hsc.ne'
    have hv := P.durationCoefficient_normalization hP hw hc
    rw [hopt,hv] at he
    exact (mul_left_cancel₀ hsc.ne' he).symm
  have hx : x∈Ioo (0:ℝ) 1 := ⟨ha.trans_le hcMem.1,hcMem.2.trans_lt hb⟩
  have hDer : deriv (fun z => optimalScalarValue P z (1-z)) x=
      π.expectedReward P-π.expectedDuration P :=
    (π.optimal_rewardDurationSlope_eq_deriv P hP hx hNorm).symm
  have hGap := (P.scalarUnit_quadraticGap_uniform hP ha hb hcMem hdMem).2
  change optimalScalarValue P y (1-y)-optimalScalarValue P x (1-x)-
    (y-x)*deriv (fun z => optimalScalarValue P z (1-z)) x≤_ at hGap
  rw [hDer,← hNorm] at hGap
  have hEq : π.scalarObjective P y (1-y)=π.scalarObjective P x (1-x)+
      (y-x)*(π.expectedReward P-π.expectedDuration P) := by
    rw [π.scalarObjective_eq P hP,π.scalarObjective_eq P hP]
    ring
  have H := mul_le_mul_of_nonneg_left hGap hsd.le
  rw [P.durationCoefficient_normalization hP hw hd,π.durationCoefficient_normalization P hP hsd.ne']
  change (w+d)*optimalScalarValue P y (1-y)-(w+d)*π.scalarObjective P y (1-y)≤_
  rw [hEq]
  nlinarith only [H]

/-- Centered second difference at a positive duration coefficient. -/
theorem Instance.durationCoefficient_secondDifference_le (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) {w c h : ℝ}
    (hw : 0<w) (hc : 0<c) (hh : 0≤h) (hsmall : h≤c/2) :
    optimalScalarValue P w (c+h)+optimalScalarValue P w (c-h)-2*optimalScalarValue P w c≤
      2*h^2/c := by
  let π := P.valuePolicy hP hw.le hc.le
  let a := w/(w+c+h)
  let b := w/(w+c)
  let d := w/(w+c-h)
  have hminus : 0<c-h := by linarith only [hc,hsmall]
  have hplus : 0<c+h := by linarith only [hc,hh]
  have hs : 0<w+c := add_pos hw hc
  have hsplus : 0<w+c+h := by linarith only [hs,hh]
  have hsminus : 0<w+c-h := by linarith only [hw,hminus]
  have ha : 0<a := div_pos hw hsplus
  have hb : 0<b := div_pos hw hs
  have hb1 : b<1 := (div_lt_one hs).mpr (by linarith only [hc])
  have hd1 : d<1 := (div_lt_one hsminus).mpr (by linarith only [hminus])
  have hab : a≤b := div_le_div_of_nonneg_left hw.le hs (by linarith only [hh])
  have hbd : b≤d := div_le_div_of_nonneg_left hw.le hsminus (by linarith only [hh])
  have hopt : π.scalarObjective P w c=optimalScalarValue P w c := P.valuePolicy_optimal hP hw hc.le
  have hPlusRegret := π.durationRegret_normalized_bound P hP hw hc hplus hopt ha hb1
    (a := a) (b := b) ⟨hab,le_rfl⟩ (by
      rw [show w+(c+h)=w+c+h by ring]
      exact ⟨le_rfl,hab⟩)
  have hMinusRegret := π.durationRegret_normalized_bound P hP hw hc hminus hopt hb hd1
    (a := b) (b := d) ⟨le_rfl,hbd⟩ (by
      rw [show w+(c-h)=w+c-h by ring]
      exact ⟨hbd,le_rfl⟩)
  have hpEq : (w+(c+h))*(1/(a^2*(1-b)))*(w/(w+(c+h))-w/(w+c))^2/2=
      ((w+c+h)/(w+c))*h^2/(2*c) := by
    dsimp only [a,b]
    field_simp [hs.ne',hsplus.ne',hc.ne',hw.ne']
    ring
  have hmEq : (w+(c-h))*(1/(b^2*(1-d)))*(w/(w+(c-h))-w/(w+c))^2/2=
      h^2/(2*(c-h)) := by
    dsimp only [b,d]
    have hdSub : 1-w/(w+c-h)=(c-h)/(w+c-h) := by field_simp; ring
    rw [hdSub,show w+(c-h)=w+c-h by ring]
    field_simp [hs.ne',hsminus.ne',hminus.ne',hw.ne']
    ring
  rw [hpEq] at hPlusRegret
  rw [hmEq] at hMinusRegret
  have hRatio : (w+c+h)/(w+c)≤2 := (div_le_iff₀ hs).mpr (by linarith only [hw,hsmall,hc])
  have hQuarter : ((w+c+h)/(w+c))*h^2/(2*c)≤h^2/c := by
    calc
      _ ≤ 2*h^2/(2*c) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRatio (sq_nonneg h)) (by positivity)
      _ = _ := by ring
  have hOther : h^2/(2*(c-h))≤h^2/c :=
    div_le_div_of_nonneg_left (sq_nonneg h) hc (by linarith only [hsmall])
  have hSum : π.scalarObjective P w (c+h)+π.scalarObjective P w (c-h)=2*optimalScalarValue P w c := by
    rw [← hopt,π.scalarObjective_eq P hP,π.scalarObjective_eq P hP,π.scalarObjective_eq P hP]
    ring
  rw [show 2*h^2/c=h^2/c+h^2/c by ring]
  linarith only [hPlusRegret,hMinusRegret,hQuarter,hOther,hSum]

end ProphetSecretary.Model
