import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One choice of constants for reward, localization and reach -/
namespace ProphetSecretary.FixedHorizon

theorem uniform_cost {μ S₀ A B E V D K L δ : ℝ} (hμ : 0 < μ)
    (hS₀ : 0 ≤ S₀) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ L+δ+50 ≤ C ∧ ∀ (S mode m p d shift g : ℝ),
      0 ≤ S → 0 ≤ mode → 0 < m → 0 ≤ p → 0 ≤ g → g ≤ 1 →
      let r := A*S*(1+S)/m+p*(B*S*(1+S)*d^2)+22*(1/m)
      r+((1+E*(1+S*(1+S)))/4+D*mode*(4+2*V)/μ)/m ≤
        C*(1+S*(1+S)+mode)/m+C*p*S*(1+S)*d^2 ∧
      (S ≤ S₀ → 3*g+2*r+2*(δ/m)+K*(8*(g^2+V/m+2/m+shift^2+2/m)) ≤
        C*(g+1/m+p*d^2+shift^2)) := by
  let t := S₀*(1+S₀)
  have ht : 0 ≤ t := by unfold t; positivity
  let R := A+23+E+D*(4+2*V)/μ
  let U := 3+8*K+2*A*t+44+2*δ+8*K*(V+4)+2*B*t
  let C := R+B+U+L+δ+50
  have hR : 0 ≤ R := by unfold R; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,by unfold C; linarith,?_⟩
  intro S mode m p d shift g hS hm' hm hp hg hg1
  let s := S*(1+S)
  have hs : 0 ≤ s := by unfold s; positivity
  have hb : B ≤ C := by unfold C; linarith
  have hr : R ≤ C := by unfold C; linarith
  have he := mul_nonneg hE hs
  have hd : 0 ≤ D*(4+2*V)/μ := by positivity
  have hcost : A*s+22+(1+E*(1+s))/4 + D*mode*(4+2*V)/μ ≤ C*(1+s+mode) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1+s+mode))
    rw [show D*mode*(4+2*V)/μ = D*(4+2*V)/μ*mode by ring]
    unfold R
    linarith only [he,hs,hE,hA,hd,mul_nonneg hA hm',mul_nonneg hE hm',
      mul_nonneg hd hs,hm']
  have hr₁ := div_le_div_of_nonneg_right hcost hm.le
  have hr₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ p*s*d^2 by positivity)
  dsimp only
  constructor
  · unfold s at hr₁ hr₂
    simp only [div_eq_mul_inv] at hr₁ ⊢
    linarith only [hr₁,hr₂]
  intro hsmall
  have hst : s ≤ t := mul_le_mul hsmall (add_le_add le_rfl hsmall) (by positivity) hS₀
  have hu : U ≤ C := by unfold C; linarith
  have h1 : 3+8*K ≤ C := by
    apply le_trans _ hu
    unfold U
    linarith [mul_nonneg hA ht,mul_nonneg hB ht,mul_nonneg hK hV]
  have h2 : 2*A*s+44+2*δ+8*K*(V+4) ≤ C := by
    apply le_trans _ hu
    unfold U
    linarith [mul_le_mul_of_nonneg_left hst hA,mul_nonneg hB ht]
  have h3 : 2*B*s ≤ C := by
    apply le_trans _ hu
    unfold U
    linarith [mul_le_mul_of_nonneg_left hst hB,mul_nonneg hA ht,mul_nonneg hK hV]
  have hg' := mul_le_of_le_one_right hg hg1
  have hg2 := mul_le_mul_of_nonneg_left hg' hK
  have h4 : 8*K ≤ C := by linarith only [h1]
  have a := mul_le_mul_of_nonneg_right h1 hg
  have b := div_le_div_of_nonneg_right h2 hm.le
  have c := mul_le_mul_of_nonneg_right h3 (show 0 ≤ p*d^2 by positivity)
  have e := mul_le_mul_of_nonneg_right h4 (sq_nonneg shift)
  unfold s at b c
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [a,b,c,e,hg2]

end ProphetSecretary.FixedHorizon
