import ProphetSecretary.Model.HalfIntervalReplay
import ProphetSecretary.Model.Bellman

/-!
# Duration remaining after a rejected canonical prefix

The future execution uses independent values and relative uniform clocks.
The continuation transport identifies its elapsed stopping time exactly,
including the terminal convention when no offer is selected.
-/
open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

/-- The canonical rejected continuation has the physical half-interval floor. -/
theorem Instance.canonical_continuation_duration_lower (P : Instance n)
    {cap w c t : ℝ} (hcap0 : 0≤cap) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤cap)
    (hw : 0<w) (hc : 0<c) (ht : t<1)
    (A : Finset (Fin n)) (H : History n) (hH : ValidPrefix A t H)
    (hReject : PrefixRejected (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule () A H) :
    c*(1-t)^2/(2*(c*(1-t)+2*w*cap))≤
      ∫ ω : World A.card Unit,
        (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule.stoppingTime
          () Finset.univ (extendValues A H ω.1) (extendClocks A t H ω.2.1)-t
        ∂(P.restrictTo A).worldLaw (Measure.dirac ()) := by
  let hP := P.integrable_maximum_of_bounded hcap
  let π := P.valuePolicy hP hw.le hc.le
  let Q := P.restrictTo A
  have hQcap : ∀ j,∀ᵐ x ∂Q.law j,x≤cap := fun j => hcap (stateEmbedding A j)
  have hQ := Q.integrable_maximum_of_bounded hQcap
  have hu : 0<1-t := sub_pos.mpr ht
  let ρ := Q.valuePolicy hQ hw.le (mul_pos hc hu).le
  have heRule : π.rule.fixedContinuation A () t H=ρ.rule :=
    P.valueThreshold_fixedContinuation hP hw.le hc.le ht.le A H hH
  have he : (fun ω : World A.card Unit => π.rule.stoppingTime () Finset.univ
      (extendValues A H ω.1) (extendClocks A t H ω.2.1)-t)=ᵐ[Q.worldLaw (Measure.dirac ())]
      (fun ω => (1-t)*ρ.realizedDuration ω) := by
    filter_upwards [Q.world_clocks_positive (Measure.dirac ())] with ω huω
    rw [π.rule.additionalDuration_extend A ht H hH () ω.1 ω.2.1 huω hReject]
    change (1-t)*(π.rule.fixedContinuation A () t H).stoppingTime () Finset.univ ω.1 ω.2.1=_
    rw [heRule]
    have hseed : ω.2.2=() := Subsingleton.elim _ _
    change _=(1-t)*ρ.rule.stoppingTime ω.2.2 Finset.univ ω.1 ω.2.1
    rw [hseed]
    rfl
  have hlower := Q.valuePolicy_expectedDuration_half_interval hcap0 hQcap hw hc hu
  rw [integral_congr_ae he,integral_const_mul]
  exact hlower

/-- A common positive delay for any rejected state before the final `s` units. -/
theorem Instance.canonical_continuation_duration_floor (P : Instance n)
    {cap w c t s : ℝ} (hcap0 : 0≤cap) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤cap)
    (hw : 0<w) (hc : 0<c) (hs : 0<s) (ht0 : 0≤t) (hts : t≤1-s)
    (A : Finset (Fin n)) (H : History n) (hH : ValidPrefix A t H)
    (hReject : PrefixRejected (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule () A H) :
    c*s^2/(2*(c+2*w*cap))≤
      ∫ ω : World A.card Unit,
        (P.valuePolicy (P.integrable_maximum_of_bounded hcap) hw.le hc.le).rule.stoppingTime
          () Finset.univ (extendValues A H ω.1) (extendClocks A t H ω.2.1)-t
        ∂(P.restrictTo A).worldLaw (Measure.dirac ()) := by
  have ht : t<1 := by linarith only [hts,hs]
  apply le_trans _ (P.canonical_continuation_duration_lower hcap0 hcap hw hc ht A H hH hReject)
  have hu : 0<1-t := sub_pos.mpr ht
  have hu1 : 1-t≤1 := by linarith only [ht0]
  have hsu : s≤1-t := by linarith only [hts]
  have hsquare : s^2≤(1-t)^2 := sq_le_sq₀ hs.le hu.le |>.mpr hsu
  have hden : 0<2*(c*(1-t)+2*w*cap) := by positivity
  have hden' : 2*(c*(1-t)+2*w*cap)≤2*(c+2*w*cap) := by
    nlinarith only [mul_le_mul_of_nonneg_left hu1 hc.le]
  apply le_trans (div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg s)) hden hden')
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare hc.le) hden.le

end ProphetSecretary.Model
