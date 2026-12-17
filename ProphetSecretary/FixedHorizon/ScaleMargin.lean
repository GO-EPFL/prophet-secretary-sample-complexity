import ProphetSecretary.FixedHorizon.ScaleBounds

/-! # A fixed positive margin in the two calibration regimes -/

open Filter Set
namespace ProphetSecretary.FixedHorizon

lemma scale_margin {lo μ κ K c S₀ α p b θ a B A n r d : ℝ}
    (hlo : 0 < lo) (hμ : 0 < μ) (hκ : 0 < κ) (hK : 0 < K) (hc : 0 < c) (hS : 0 ≤ S₀)
    (hα : 0 < α) (hp : 0 < p) (hpθ : p < θ) (hb : 0 < b)
    (hθ : K*θ = κ/64) (ha : a ≤ min (lo*b/2) (2*b)) (hB : B = K*(2+S₀*(1+S₀)))
    (hpay : 4*B*p*α^2 < lo*b)
    (hfar : 4*b < (lo/400)*θ*α^2) (hnear : 4*b < (c/4)*p*α)
    (hA : 0 < A) (hn : 0 < n)
    (hdL : α^2/4 ≤ n*d^2) (hdU : n*d^2 ≤ α^2) (hdR : α/4 ≤ n*(d/r))
    (hshift : b^2/n ≤ θ*α^2) (hfit : 1/A ≤ θ*α^2) (her : B/A ≤ lo*b/4)
    (heq : B/A ≤ b) (S L g F G R Q : ℝ)
    (hS₁ : 0 ≤ S) (hg : 0 ≤ g) (hF : 0 ≤ F)
    (hlarge : S₀ < S → (K*(1+S*(1+S)+(1+L))/(A*n) + K*p*S*(1+S)*d^2 ≤ μ/4*F) ∧
      2*θ*α^2*A ≤ A*n*g)
    (hR : μ/4*F + lo*(b/n) - K*(1+S*(1+S)+(if S≤S₀ then 1 else 1+L))/(A*n) -
      K*p*S*(1+S)*d^2 ≤ R)
    (hG : S≤S₀ → G ≤ K*(g+1/(A*n)+p*d^2+(b/n)^2))
    (hQ : (lo/400)*g-b/n-K/(A*n) ≤ Q)
    (hQ' : S≤S₀ → G≤κ*d^2/2 → (lo/400)*g-b/n-K/(A*n)+p*(c*d/r) ≤ Q) :
    a/n ≤ R ∧ a/n ≤ Q := by
  have hθ0 := hp.trans hpθ
  have hB₀ : K ≤ B := by
    rw [hB]
    exact le_mul_of_one_le_right hK.le (by nlinarith only [hS,sq_nonneg S₀])
  have hB1 := hK.trans_le hB₀
  have hQerr := div_le_div_of_nonneg_right hB₀ hA.le
  have hQscale : (lo/400)*(n*g) - b - B/A ≤ n*Q := by
    have ht := mul_le_mul_of_nonneg_left hQ hn.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hn.ne', show n*(K/(A*n)) = K/A by field_simp] at ht
    linarith only [ht,hQerr]
  have hRscale : lo*b - B/A - B*p*α^2 ≤ n*R := by
    by_cases hs : S ≤ S₀
    · rw [if_pos hs] at hR
      have hS2 : S*(1+S) ≤ S₀*(1+S₀) :=
        mul_le_mul hs (add_le_add le_rfl hs) (by positivity) hS
      have hB2 : K*(1+S*(1+S)+1) ≤ B := by
        rw [hB]
        exact mul_le_mul_of_nonneg_left (by linarith only [hS2]) hK.le
      have hB3 : K*S*(1+S) ≤ B := by linarith only [hB2,hK]
      have hcost := mul_le_mul (mul_le_mul_of_nonneg_right hB3 hp.le) hdU
        (mul_nonneg hn.le (sq_nonneg d)) (mul_nonneg hB1.le hp.le)
      have ht := mul_le_mul_of_nonneg_left hR hn.le
      rw [mul_sub,mul_sub,mul_add,←mul_assoc n lo, mul_comm n lo,mul_assoc lo n,
        mul_div_cancel₀ _ hn.ne',show n*(K*(1+S*(1+S)+1)/(A*n)) =
          K*(1+S*(1+S)+1)/A by field_simp] at ht
      linarith only [ht,hcost,div_le_div_of_nonneg_right hB2 hA.le,
        show 0 ≤ n*(μ/4*F) by positivity]
    · rw [if_neg hs] at hR
      have hu : lo*(b/n) ≤ R := by linarith only [hR,(hlarge (lt_of_not_ge hs)).1]
      have ht := mul_le_mul_of_nonneg_left hu hn.le
      rw [← mul_assoc,mul_comm n lo,mul_assoc,mul_div_cancel₀ _ hn.ne'] at ht
      linarith only [ht,show 0 ≤ B/A by positivity,show 0 ≤ B*p*α^2 by positivity]
  have hextra (hgsmall : n*g ≤ θ*α^2) :
      (lo/400)*(n*g) - b - B/A + (c/4)*p*α ≤ n*Q := by
    have hs : S ≤ S₀ := by
      by_contra! hs
      linarith only [(hlarge hs).2,mul_le_mul_of_nonneg_left hgsmall hA.le,
        show 0 < θ*α^2*A by positivity]
    have hGG : G ≤ κ*d^2/2 := by
      apply le_of_mul_le_mul_left _ hn
      have h1 := mul_le_mul_of_nonneg_left (hG hs) hn.le
      have h2 : n*(g+1/(A*n)+p*d^2+(b/n)^2) ≤ 4*(θ*α^2) := by
        rw [mul_add,mul_add,mul_add,show n*(1/(A*n)) = 1/A by field_simp,
          show n*(b/n)^2 = b^2/n by field_simp]
        linarith only [hgsmall,hfit,hshift,mul_le_mul_of_nonneg_left hdU hp.le,
          mul_le_mul_of_nonneg_right hpθ.le (sq_nonneg α)]
      linarith only [h1,mul_le_mul_of_nonneg_left h2 hK.le,
        congrArg (fun t => t*α^2) hθ,mul_le_mul_of_nonneg_left hdL hκ.le,
        show 0 ≤ κ*α^2 by positivity]
    have ht := mul_le_mul_of_nonneg_left (hQ' hs hGG) hn.le
    rw [mul_add,mul_sub,mul_sub,mul_div_cancel₀ _ hn.ne',
      show n*(K/(A*n)) = K/A by field_simp] at ht
    have hc1 := mul_le_mul_of_nonneg_left hdR (show 0 ≤ p*c by positivity)
    rw [show c*d/r = c*(d/r) by ring] at ht
    linarith only [ht,hQerr,hc1]
  obtain ⟨hr,hq⟩ := simultaneous_margins (mul_nonneg hn.le hg)
    (show 0 < lo/400 by positivity) hpay hfar hnear her heq hRscale hQscale hextra
  constructor
  · exact (div_le_iff₀ hn).mpr ((ha.trans (min_le_left _ _)).trans (hr.trans_eq (mul_comm _ _)))
  · exact (div_le_iff₀ hn).mpr ((ha.trans (min_le_right _ _)).trans (hq.trans_eq (mul_comm _ _)))

end ProphetSecretary.FixedHorizon
