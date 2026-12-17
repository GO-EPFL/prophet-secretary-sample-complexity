import ProphetSecretary.FixedHorizon.ScaleMargin

/-! # Uniform choices of the displacement, mixing probability and sample budget

All constants are fixed before the instance. The integer sample multiplier
also pays for the pilot losses when the bounded learner is used on an
unbounded instance.
-/

open Filter Set
namespace ProphetSecretary.FixedHorizon

set_option maxHeartbeats 800000 in
theorem choose_scale {lo μ κ d₀ H c S₀ η K : ℝ}
    (hlo : 0 < lo) (hμ : 0 < μ) (hκ : 0 < κ) (hd₀ : 0 < d₀) (_hH : 0 < H)
    (hc : 0 < c) (hS : 0 ≤ S₀) (hη : 0 < η) (hK : 0 < K) :
    ∃ (A : ℕ) (α p b a : ℝ), 0 < A ∧ 0 < α ∧ p ∈ Icc (0:ℝ) 1 ∧ 0 < b ∧ 0 < a ∧
      6 ≤ a*A ∧ ∀ᶠ n : ℕ in atTop,
      let m := ((A*n:ℕ):ℝ)
      let d := α/root n
      let shift := b/(n:ℝ)
      d ∈ Ioc (0:ℝ) d₀ ∧ H ≤ m*d^2 ∧ shift ≤ 1/4 ∧ a/n ≤ 1/8 ∧
      ∀ S L g F G R Q : ℝ, 0 ≤ S → S ≤ L → L ≤ 2*Real.log m → 0 ≤ g → 0 ≤ F →
        (S₀ < S → η/(1+L) ≤ F) → (S₀ < S → η/(1+L) ≤ g) →
        (μ/4*F + lo*shift - K*(1+S*(1+S)+(if S≤S₀ then 1 else 1+L))/m -
          K*p*S*(1+S)*d^2 ≤ R) →
        (S ≤ S₀ → G ≤ K*(g+1/m+p*d^2+shift^2)) →
        ((lo/400)*g-shift-K/m ≤ Q) →
        (S ≤ S₀ → G ≤ κ*d^2/2 → (lo/400)*g-shift-K/m+p*(c*d/root n) ≤ Q) →
        a/n ≤ R ∧ a/n ≤ Q := by
  let B := K*(2+S₀*(1+S₀))
  let θ := κ/(64*K)
  have hB : 0 < B := by unfold B; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hθeq : K*θ = κ/64 := by unfold θ; field_simp
  obtain ⟨α,p,b,hα,hp,hpθ,hp1,hb,hpay,hfar,hnear⟩ :=
    choose_count_parameters hB hlo (show 0 < (lo/400)*θ by positivity)
      (show 0 < c/4 by positivity) hθ
  let a := min (lo*b/2) (2*b)
  have ha : 0 < a := by unfold a; positivity
  let J := max (max (6/a) (4*H/α^2)) (max (1/(θ*α^2)) (max (B/(lo*b/4)) (B/b)))
  obtain ⟨A,hAJ⟩ := exists_nat_gt J
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hAJ
  obtain ⟨h3,h4⟩ := max_lt_iff.mp h1
  obtain ⟨h5,h6⟩ := max_lt_iff.mp h2
  obtain ⟨h7,h8⟩ := max_lt_iff.mp h6
  have hA : 0 < (A:ℝ) := lt_trans (by positivity) h3
  have hAn := Nat.cast_pos.mp hA
  have hfit := (div_le_iff₀ hA).mpr
    (by linarith only [(div_lt_iff₀ (by positivity : 0 < θ*α^2)).mp h5] :
      1 ≤ θ*α^2*(A:ℝ))
  have her : B/(A:ℝ) ≤ lo*b/4 := (div_le_iff₀ hA).mpr
    (by linarith only [(div_lt_iff₀ (by positivity : 0 < lo*b/4)).mp h7])
  have heq : B/(A:ℝ) ≤ b := (div_le_iff₀ hA).mpr
    (by linarith only [(div_lt_iff₀ hb).mp h8])
  have hA6 : 6 ≤ a*A := by linarith only [(div_lt_iff₀ ha).mp h3]
  refine ⟨A,α,p,b,a,hAn,hα,⟨hp.le,hp1.le⟩,hb,ha,hA6,?_⟩
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp
    (scale_far_absorption hK hp.le hA hα hμ hη (show 0 < 2*θ by positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop m₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((α/d₀)^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*b)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b^2/(θ*α^2)))]
    with n hn hnm hnα hnb hna hnt
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 < root n := by unfold root; positivity
  have hd₁ : α/root n ≤ d₀ := by
    have hsq := hnα.trans (root_sq n)
    have hd₂ : α/d₀ ≤ root n := by nlinarith only [hsq,hr]
    exact (div_le_iff₀ hr).mpr (by linarith only [(div_le_iff₀ hd₀).mp hd₂])
  obtain ⟨hdL,hdU,hdR⟩ := scale_ratio hn hα
  have hmd : H ≤ ((A*n:ℕ):ℝ)*(α/root n)^2 := by
    rw [Nat.cast_mul]
    linarith only [(div_lt_iff₀ (sq_pos_of_pos hα)).mp h4, mul_le_mul_of_nonneg_left hdL hA.le]
  have hu : ((A*n:ℕ):ℝ)*(α/root n)^2 ≤ A*α^2 := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hdU hA.le
  have hshift : b^2/(n:ℝ) ≤ θ*α^2 := (div_le_iff₀ hn').mpr
    (by linarith only [(div_le_iff₀ (by positivity : 0 < θ*α^2)).mp hnt])
  refine ⟨⟨div_pos hα hr,hd₁⟩,hmd,(div_le_iff₀ hn').mpr (by linarith only [hnb]),
    (div_le_iff₀ hn').mpr (by linarith only [hna]),?_⟩
  intro S L g F G R Q hs hsl hl hg hF hfarF hfarg hR hG hQ hQ'
  have haM : m₀ ≤ A*n := hnm.trans (Nat.le_mul_of_pos_left n hAn)
  have hlarge (hs' : S₀ < S) :=
    hm₀ _ haM S L F g _ hs hsl hl hu (hfarF hs') (hfarg hs')
  simp only [Nat.cast_mul] at hlarge hR hG hQ hQ'
  exact scale_margin hlo hμ hκ hK hc hS hα hp hpθ hb hθeq (le_refl a) rfl
    hpay hfar hnear hA hn' hdL hdU hdR hshift hfit her heq S L g F G R Q
    hs hg hF hlarge hR hG hQ hQ'

end ProphetSecretary.FixedHorizon
