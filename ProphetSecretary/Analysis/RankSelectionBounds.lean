import Mathlib.Tactic

/-!
# Two selection bounds from the recovered-shift budget

The same inequality bounds total selection and selection outside the top
ranks. Constants are explicit before they are used in the first-moment
argument.
-/

namespace ProphetSecretary.Analysis

lemma rankSelectionBounds {C ρ a p pD e d : ℝ}
    (hC1 : C≤1) (hρ1 : ρ≤1)
    (ha : 0<a) (ha2 : a≤1/2) (hp : 0≤p) (hpD : 0≤pD)
    (he : 0≤e) (heSmall : e≤a*ρ/4) (hd : d≤a*ρ/4)
    (hBudget : a*p+(1-a)*pD≤C*(a+(1-a)*e)+d) :
    p≤C+ρ/2 ∧ pD≤4*a := by
  have ha1 : 0≤1-a := by linarith only [ha2]
  have hCE : C*((1-a)*e)≤e := by
    calc
      _ ≤ (1-a)*e := mul_le_of_le_one_left (mul_nonneg ha1 he) hC1
      _ ≤ e := mul_le_of_le_one_left he (by linarith only [ha.le])
  have hP : a*p≤C*a+e+d := by nlinarith only [hBudget,mul_nonneg ha1 hpD,hCE]
  have hP' : p≤C+ρ/2 := by nlinarith only [hP,heSmall,hd,ha]
  have hD : (1-a)*pD≤a+(1-a)*e+d := by
    have hScale := mul_le_mul_of_nonneg_right hC1 (add_nonneg ha.le (mul_nonneg ha1 he))
    nlinarith only [hBudget,hScale,mul_nonneg ha.le hp]
  have hE : e≤a/4 := heSmall.trans (by nlinarith only [hρ1,ha.le])
  have hd' : d≤a/4 := hd.trans (by nlinarith only [hρ1,ha.le])
  have hHalf : (1/2:ℝ)*pD≤(1-a)*pD :=
    mul_le_mul_of_nonneg_right (by linarith only [ha2]) hpD
  have hDE : (1-a)*e≤e := mul_le_of_le_one_left he (by linarith only [ha.le])
  exact ⟨hP',by linarith only [hHalf,hD,hDE,hE,hd',ha]⟩

end ProphetSecretary.Analysis
