import ProphetSecretary.FixedHorizon.TargetSupport
import ProphetSecretary.FixedHorizon.DurationResponse
import ProphetSecretary.Statistics.FixedReferenceRatioMoments

/-!
# The empirical target and localization of the minimizing coefficient

A countable dense set suffices for the measurability of the minimum value.
The pointwise bounds below work for every minimizer, so its selection
requires no measurability hypothesis.
-/
open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration
variable {n m : ℕ} [NeZero m]

noncomputable def empiricalTarget (lo hi : ℝ) (a : Fin n × Fin m → ℝ) : ℝ :=
  min (3/4) ((trainingInstance a).intervalScalarRatio lo hi)

lemma measurable_empiricalTarget {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) :
    Measurable (empiricalTarget (n:=n) (m:=m) lo hi) := by
  haveI : Nonempty (Icc lo hi) := ⟨⟨lo, le_rfl, hlh⟩⟩
  let f := TopologicalSpace.denseSeq (Icc lo hi)
  have hF : DenseRange f := TopologicalSpace.denseRange_denseSeq _
  have hm (x : Icc lo hi) :
      Measurable (fun a : Fin n × Fin m → ℝ => (trainingInstance a).durationScalarRatio x) := by
    have hV := measurable_optimalScalarValue_totalEmpirical
      (y:=fun a : (Fin n × Fin m) → ℝ => reservoirCoordinates.symm a)
      (w:=fun _ => 1) (c:=fun _ => (x:ℝ)) (fun i j => measurable_pi_apply (i,j))
      measurable_const measurable_const (fun _ => by norm_num) (fun _ => hlo.le.trans x.2.1)
    exact hV.div (measurable_empiricalExpectedMaximum.add_const (x:ℝ))
  apply measurable_const.min
  apply measurable_of_Iio
  intro x
  have hset : (fun a : Fin n × Fin m → ℝ =>
      (trainingInstance a).intervalScalarRatio lo hi) ⁻¹' Iio x =
      ⋃ j, {a | (trainingInstance a).durationScalarRatio (f j) < x} := by
    ext a
    let Q := trainingInstance a
    have hQ : Integrable Instance.maximum Q.valuesLaw := totalEmpiricalInstance_integrable _
    rw [mem_iUnion]
    constructor
    · intro h
      have hi' : Q.intervalScalarRatio lo hi < x := h
      obtain ⟨z,hz,hmin,_⟩ := Q.exists_intervalScalarRatio_minimizer hQ hlo hlh
      let V := fun t : Icc lo hi => Q.durationScalarRatio t
      have hC : Continuous V := continuousOn_iff_continuous_restrict.mp
        (Q.durationScalarRatio_continuousOn_interval hQ hlo)
      exact hF.exists_mem_open (hC.isOpen_preimage _ isOpen_Iio)
        ⟨⟨z,hz⟩,hmin.symm.trans_lt hi'⟩
    · rintro ⟨j,hj⟩
      exact (Q.intervalScalarRatio_le_at hQ hlo (f j).2).trans_lt hj
  rw [hset]
  exact MeasurableSet.iUnion fun j => measurableSet_lt (hm (f j)) measurable_const

lemma empiricalTarget_integrable (P : Instance n) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) :
    Integrable (empiricalTarget lo hi) (P.trainingCoordinateLaw m) := by
  apply Integrable.of_bound (measurable_empiricalTarget hlo hlh).aestronglyMeasurable 1
  refine Eventually.of_forall fun a => ?_
  obtain ⟨h1,h2⟩ := (trainingInstance a).intervalScalarRatio_bounds (totalEmpiricalInstance_integrable _)
    hlo hlh
  have hn := optimalCompetitiveRatio_nonnegative.trans h1
  rw [Real.norm_eq_abs,empiricalTarget,abs_of_nonneg (le_min (by norm_num : (0:ℝ) ≤ 3/4) hn)]
  exact (min_le_right _ _).trans h2

lemma empiricalTarget_gap (Q : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    {lo hi x : ℝ} (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hx : x ∈ Icc lo hi)
    (hmin : Q.intervalScalarRatio lo hi = Q.durationScalarRatio x)
    (hmax : Q.expectedMaximum ≤ 1) :
    scalarGap Q 1 x ≤ 100 * (min (3/4) (Q.intervalScalarRatio lo hi) - optimalCompetitiveRatio) := by
  let γ := Q.intervalScalarRatio lo hi
  have h0 := Q.expectedMaximum_nonnegative
  have hn : 0 < Q.expectedMaximum + x := by linarith only [hlo,hx.1,h0]
  have hr := Q.intervalScalarRatio_bounds hQ hlo (hx.1.trans hx.2)
  have he := (eq_div_iff hn.ne').mp hmin
  change γ * (Q.expectedMaximum+x) = optimalScalarValue Q 1 x at he
  have hgap : scalarGap Q 1 x = (γ-optimalCompetitiveRatio)*(Q.expectedMaximum+x) := by
    unfold scalarGap
    rw [one_mul,← he]
    ring
  rw [hgap]
  have hG : γ-optimalCompetitiveRatio ≤ 1 := by
    unfold γ
    linarith only [hr.2,optimalCompetitiveRatio_nonnegative]
  have hg0 : 0 ≤ γ - optimalCompetitiveRatio := sub_nonneg.mpr hr.1
  have htop : Q.expectedMaximum + x ≤ 2 := by linarith only [hx.2,hhi,hmax]
  apply (mul_le_mul_of_nonneg_left htop hg0).trans
  by_cases h : 3/4 ≤ γ
  · rw [min_eq_left h]
    linarith only [hG,optimalCompetitiveRatio_le_seventyThreeHundredths]
  · rw [min_eq_right (le_of_not_ge h)]
    unfold γ at *
    linarith only [hg0]

end ProphetSecretary.FixedHorizon
