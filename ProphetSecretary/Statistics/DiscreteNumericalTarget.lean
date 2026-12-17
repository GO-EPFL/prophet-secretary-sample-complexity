import ProphetSecretary.Model.IntervalScalarRatio
import ProphetSecretary.Model.HalfGuarantee
import ProphetSecretary.Analysis.FiniteGridBracket

/-!
# The upward-adjusted numerical target on the policy grid

The numerator is increased by the query tolerance before minimizing.
Accurate queries therefore bound the clipped full-information ratio
from below. A grid point immediately below a ratio minimizer gives
the explicit upper error of three tolerances divided by the lower
coefficient.
-/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Model
variable {J m n : ℕ}

noncomputable def clipCalibrationTarget (x : ℝ) : ℝ := max (1/2) (min (3/4) x)

lemma clipCalibrationTarget_range (x : ℝ) : clipCalibrationTarget x∈Icc (1/2:ℝ) (3/4) := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

noncomputable def discreteNumericalTarget (M : ℝ) (z : Fin (J+1) → ℝ) (m : ℕ)
    (v : Fin (J+1) → ℝ) : ℝ :=
  clipCalibrationTarget (Finset.univ.inf' ⟨0,Finset.mem_univ _⟩
    (fun j => (v j+1/(m:ℝ))/(M+z j)))

lemma discreteNumericalTarget_range (M : ℝ) (z : Fin (J+1) → ℝ) (m : ℕ) (v : Fin (J+1) → ℝ) :
    discreteNumericalTarget M z m v∈Icc (1/2:ℝ) (3/4) := clipCalibrationTarget_range _

lemma measurable_discreteNumericalTarget (z : Fin (J+1) → ℝ) (m : ℕ) :
    Measurable (fun p : ℝ × (Fin (J+1) → ℝ) => discreteNumericalTarget p.1 z m p.2) := by
  have hInf : Measurable ((Finset.univ : Finset (Fin (J+1))).inf' ⟨0,Finset.mem_univ _⟩
      (fun j (p : ℝ × (Fin (J+1) → ℝ)) => (p.2 j+1/(m:ℝ))/(p.1+z j))) :=
    Finset.inf'_induction ⟨0,Finset.mem_univ _⟩ _ (fun _f hf _g hg => hf.inf hg)
      (fun j _ => (((measurable_pi_apply j).comp measurable_snd).add_const _).div (measurable_fst.add_const _))
  have h := (measurable_const (a := (1/2:ℝ))).max ((measurable_const (a := (3/4:ℝ))).min hInf)
  convert h using 1
  funext p
  simp only [discreteNumericalTarget,clipCalibrationTarget,Finset.inf'_apply]

/-- Accurate target calls for an actual product instance, including a
zero-maximum auxiliary product. The grid and constants are deterministic. -/
theorem discreteNumericalTarget_accuracy (Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) {lo hi : ℝ} (hlo : 0<lo)
    (z : Fin (J+1) → ℝ) (hRange : ∀ j,z j∈Icc lo hi)
    (hz0 : z 0=lo) (hzJ : z (Fin.last J)=hi)
    (hm : 0<m)
    (hMesh : ∀ (j : Fin (J+1)) (hj : j.val<J),z ⟨j.val+1,by omega⟩-z j≤1/(m:ℝ))
    (v : Fin (J+1) → ℝ)
    (hAcc : ∀ j,|v j-optimalScalarValue Q 1 (z j)|≤1/(m:ℝ)) :
    min (3/4) (Q.intervalScalarRatio lo hi)≤discreteNumericalTarget Q.expectedMaximum z m v ∧
      discreteNumericalTarget Q.expectedMaximum z m v≤min (3/4) (Q.intervalScalarRatio lo hi)+3/((m:ℝ)*lo) := by
  let Γ := Q.intervalScalarRatio lo hi
  let raw := (Finset.univ : Finset (Fin (J+1))).inf' ⟨0,Finset.mem_univ _⟩
    (fun j => (v j+1/(m:ℝ))/(Q.expectedMaximum+z j))
  have hmR : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hlh : lo≤hi := (hRange 0).1.trans (hRange 0).2
  have hΓ := Q.intervalScalarRatio_bounds hQ hlo hlh
  have hHalf : 1/2≤Γ := half_le_optimalCompetitiveRatio.trans hΓ.1
  have he : 0≤3/((m:ℝ)*lo) := by positivity
  have hRaw : Γ≤raw := by
    apply Finset.le_inf'
    intro j _
    have hd : 0<Q.expectedMaximum+z j := by linarith only [Q.expectedMaximum_nonnegative,hlo,(hRange j).1]
    have h := Q.intervalScalarRatio_le_at hQ hlo (hRange j)
    have hv := (abs_le.mp (hAcc j)).1
    exact h.trans ((div_le_div_iff_of_pos_right hd).mpr (by linarith only [hv]))
  obtain ⟨zstar,hStar,hMin,_⟩ := Q.exists_intervalScalarRatio_minimizer hQ hlo hlh
  have hStarGrid : zstar∈Icc (z 0) (z (Fin.last J)) := by simpa only [hz0,hzJ] using hStar
  obtain ⟨j,hj,hClose⟩ := ProphetSecretary.Analysis.exists_gridPoint_below z
    (show 0≤1/(m:ℝ) by positivity) hStarGrid hMesh
  have hValue := optimalScalarValue_mono Q hQ zero_le_one
    (hlo.le.trans (hRange j).1) le_rfl hj
  have hNum : v j+1/(m:ℝ)≤Γ*(Q.expectedMaximum+zstar)+2/(m:ℝ) := by
    have hv := (abs_le.mp (hAcc j)).2
    have hd : 0<Q.expectedMaximum+zstar := by linarith only [Q.expectedMaximum_nonnegative,hlo,hStar.1]
    have hMin' : Γ*(Q.expectedMaximum+zstar)=optimalScalarValue Q 1 zstar := (eq_div_iff hd.ne').mp hMin
    simp only [div_eq_mul_inv,one_mul] at hv ⊢
    nlinarith only [hv,hValue,hMin']
  have hΓ1 : Γ≤1 := hΓ.2
  have hAdj := mul_le_mul_of_nonneg_right hΓ1 (show 0≤zstar-z j by linarith only [hj])
  simp only [one_mul] at hAdj
  have hScaled : (3/(m:ℝ))≤(3/((m:ℝ)*lo))*(Q.expectedMaximum+z j) := by
    have hd : lo≤Q.expectedMaximum+z j := by linarith only [Q.expectedMaximum_nonnegative,(hRange j).1]
    have h := mul_le_mul_of_nonneg_left hd he
    have hEq : (3/((m:ℝ)*lo))*lo=3/(m:ℝ) := by field_simp
    rwa [hEq] at h
  have hRatio : (v j+1/(m:ℝ))/(Q.expectedMaximum+z j)≤Γ+3/((m:ℝ)*lo) := by
    apply (div_le_iff₀ (show 0<Q.expectedMaximum+z j by linarith only [Q.expectedMaximum_nonnegative,hlo,(hRange j).1])).mpr
    simp only [div_eq_mul_inv,one_mul] at hNum hClose hScaled ⊢
    nlinarith only [hNum,hAdj,hClose,hScaled]
  have hRawUpper : raw≤Γ+3/((m:ℝ)*lo) :=
    (Finset.inf'_le _ (Finset.mem_univ j)).trans hRatio
  change min (3/4) Γ≤clipCalibrationTarget raw ∧ clipCalibrationTarget raw≤min (3/4) Γ+3/((m:ℝ)*lo)
  refine ⟨(min_le_min_left (3/4) hRaw).trans (le_max_right _ _),?_⟩
  by_cases hΓhi : Γ≤3/4
  · rw [min_eq_right hΓhi]
    apply max_le
    · linarith only [hHalf,he]
    · exact (min_le_right _ _).trans hRawUpper
  · rw [min_eq_left (not_le.mp hΓhi).le]
    exact (clipCalibrationTarget_range raw).2.trans (le_add_of_nonneg_right he)

end ProphetSecretary.Statistics.Calibration
