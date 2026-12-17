import ProphetSecretary.Probability.FairBitUniform
import ProphetSecretary.Probability.UniformClockReflection
import ProphetSecretary.Probability.OrderedDurationIndex

/-! # Upward uniform rounding for validation comparisons -/

open MeasureTheory Set

namespace ProphetSecretary.Probability

noncomputable def uniformGridUp (N : ℕ) (hN : 0<N) (u : ℝ) : ℝ :=
  1-uniformGridRound N hN (1-u)

lemma measurable_uniformGridUp (N : ℕ) (hN : 0<N) : Measurable (uniformGridUp N hN) :=
  measurable_const.sub ((measurable_uniformGridRound N hN).comp (measurable_const.sub measurable_id))

lemma uniformGridRound_ge_grid_iff (N : ℕ) (hN : 0<N) (j : ℕ) {v : ℝ}
    (hv : v∈Ico (0:ℝ) 1) :
    (j:ℝ)/(N:ℝ)≤uniformGridRound N hN v ↔ (j:ℝ)/(N:ℝ)≤v := by
  have hNr : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have he : uniformGridRound N hN v=(⌊(N:ℝ)*v⌋₊:ℝ)/(N:ℝ) := by
    simp only [uniformGridRound,gridPoint,uniformGridIndex_of_lt_one N hN hv.1 hv.2]
  rw [he,div_le_div_iff_of_pos_right hNr,Nat.cast_le,Nat.le_floor_iff (mul_nonneg hNr.le hv.1),
    div_le_iff₀ hNr,mul_comm v (N:ℝ)]

/-- Upward rounding preserves every comparison with a timestamp on the
same grid, including zero and the terminal time one. -/
lemma uniformGridUp_le_grid_iff (N : ℕ) (hN : 0<N) (k : ℕ) (hk : k≤N) {u : ℝ}
    (hu : u∈Ioc (0:ℝ) 1) :
    uniformGridUp N hN u≤(k:ℝ)/(N:ℝ) ↔ u≤(k:ℝ)/(N:ℝ) := by
  have hv : 1-u∈Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,by linarith only [hu.1]⟩
  have h := uniformGridRound_ge_grid_iff N hN (N-k) hv
  have hgrid : ((N-k:ℕ):ℝ)/(N:ℝ)=1-(k:ℝ)/(N:ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp
  rw [hgrid] at h
  unfold uniformGridUp
  constructor
  · intro hup
    have hd : 1-(k:ℝ)/(N:ℝ)≤uniformGridRound N hN (1-u) := by linarith only [hup]
    have hu' := h.mp hd
    linarith only [hu']
  · intro hup
    have hd : 1-(k:ℝ)/(N:ℝ)≤1-u := by linarith only [hup]
    have hr := h.mpr hd
    linarith only [hr]

lemma orderedDurationIndex_uniformGridUp {J : ℕ} (N : ℕ) (hN : 0<N)
    (t : Fin (J+1) → ℝ) (ht : ∀ j,∃ k : ℕ,k≤N ∧ t j=(k:ℝ)/(N:ℝ))
    {u : ℝ} (hu : u∈Ioc (0:ℝ) 1) :
    orderedDurationIndex t (uniformGridUp N hN u)=orderedDurationIndex t u := by
  unfold orderedDurationIndex
  apply Finset.inf'_congr _ rfl
  intro j _
  obtain ⟨k,hk,he⟩ := ht j
  have hc : uniformGridUp N hN u≤t j ↔u≤t j := by rw [he]; exact uniformGridUp_le_grid_iff N hN k hk hu
  by_cases h : u≤t j
  · simp only [if_pos h,if_pos (hc.mpr h)]
  · simp only [if_neg h,if_neg (mt hc.mp h)]

noncomputable def upwardUniformGridLaw (N : ℕ) (hN : 0<N) : Measure ℝ :=
  Model.Instance.uniformClock.map (uniformGridUp N hN)

instance (N : ℕ) (hN : 0<N) : IsProbabilityMeasure (upwardUniformGridLaw N hN) :=
  Measure.isProbabilityMeasure_map (measurable_uniformGridUp N hN).aemeasurable

def countedUpwardDyadicUniform (b : ℕ) (bits : Fin b → Bool) : ℚ × ℕ :=
  let q := countedDyadicUniform b bits
  (1-q.1,q.2+2)

lemma countedUpwardDyadicUniform_bits (b : ℕ) (bits : Fin b → Bool) :
    (countedUpwardDyadicUniform b bits).2=b+2 := by
  simp only [countedUpwardDyadicUniform,countedDyadicUniform_reads]

lemma map_countedUpwardDyadicUniform (b : ℕ) :
    (fairBitVectorLaw b).map (fun bits => ((countedUpwardDyadicUniform b bits).1:ℝ))=
      upwardUniformGridLaw (2^b) (by positivity) := by
  let down := uniformGridRound (2^b) (by positivity)
  let reflect := fun t : ℝ => 1-t
  have hDown : Measurable down := measurable_uniformGridRound _ _
  have hReflect : Measurable reflect := by fun_prop
  have hCompose : Measurable (reflect ∘ down) := hReflect.comp hDown
  have h := map_countedDyadicUniform b
  have hmap : (fun bits => ((countedUpwardDyadicUniform b bits).1:ℝ))=
      reflect ∘ (fun bits => ((countedDyadicUniform b bits).1:ℝ)) := by
    funext bits
    simp only [countedUpwardDyadicUniform,Rat.cast_sub,Rat.cast_one,Function.comp_apply,reflect]
  rw [hmap,←Measure.map_map (by fun_prop : Measurable reflect) (measurable_of_countable _),h]
  change (Model.Instance.uniformClock.map down).map reflect=_
  rw [Measure.map_map (by fun_prop : Measurable reflect) (measurable_uniformGridRound _ _)]
  have hRef := uniformClock_reflection_measurePreserving.map_eq
  have hSame := congrArg (fun μ : Measure ℝ => μ.map (reflect ∘ down)) hRef
  rw [Measure.map_map hCompose (by fun_prop : Measurable reflect)] at hSame
  exact hSame.symm

end ProphetSecretary.Probability
