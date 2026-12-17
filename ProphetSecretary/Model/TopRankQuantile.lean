import ProphetSecretary.Analysis.StieltjesCrossing
import ProphetSecretary.Model.TopRankSegment
import Mathlib.Probability.CDF

/-!
# Quantile levels for finite upper rank segments

The sum of marginal distribution functions has total increase equal to
the number of identities. Its jump at a value is the sum of the marginal
atoms there. A crossing brackets the prescribed expected tail count.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def Instance.aggregateCDF (P : Instance n) : StieltjesFunction ℝ := ∑ i,cdf (P.law i)

lemma Instance.aggregateCDF_apply (P : Instance n) (x : ℝ) : P.aggregateCDF x=∑ i,cdf (P.law i) x := by
  have h (s : Finset (Fin n)) : (∑ i∈s,cdf (P.law i)) x=∑ i∈s,cdf (P.law i) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.sum_insert hi,StieltjesFunction.add_apply,ih]
  exact h Finset.univ

lemma Instance.aggregateCDF_atTop (P : Instance n) :
    Tendsto P.aggregateCDF atTop (𝓝 (n : ℝ)) := by
  change Tendsto (fun x => P.aggregateCDF x) _ _
  simp_rw [P.aggregateCDF_apply]
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => tendsto_cdf_atTop (P.law i))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h

lemma Instance.aggregateCDF_measure (P : Instance n) : P.aggregateCDF.measure=∑ i,P.law i := by
  have h (s : Finset (Fin n)) : (∑ i∈s,cdf (P.law i)).measure=∑ i∈s,P.law i := by
    induction s using Finset.induction_on with
    | empty => simp [StieltjesFunction.measure_zero]
    | @insert a s ha ih => simp only [Finset.sum_insert ha,StieltjesFunction.measure_add,measure_cdf,ih]
  exact h Finset.univ

lemma Instance.aggregateCDF_le_size (P : Instance n) (x : ℝ) : P.aggregateCDF x≤n := by
  rw [P.aggregateCDF_apply]
  calc
    _ ≤ ∑ _i : Fin n,(1 : ℝ) := Finset.sum_le_sum (fun i _ => cdf_le_one _ _)
    _ = _ := by simp

lemma Instance.tailCount_eq_size_sub_aggregateCDF (P : Instance n) (x : ℝ) :
    P.tailCount x=(n : ℝ)-P.aggregateCDF x := by
  have h := P.aggregateCDF.measure_Ioi P.aggregateCDF_atTop x
  rw [P.aggregateCDF_measure,Measure.finsetSum_apply] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),ENNReal.toReal_ofReal
    (sub_nonneg.mpr (P.aggregateCDF_le_size x))] at hr
  exact hr

lemma Instance.closedTailCount_eq_size_sub_aggregateCDF_left (P : Instance n) (x : ℝ) :
    (∑ i,(P.law i).real (Ici x))=(n : ℝ)-Function.leftLim P.aggregateCDF x := by
  have h := P.aggregateCDF.measure_Ici P.aggregateCDF_atTop x
  rw [P.aggregateCDF_measure,Measure.finsetSum_apply] at h
  have hr := congrArg ENNReal.toReal h
  have hL : Function.leftLim P.aggregateCDF x≤n :=
    (P.aggregateCDF.mono.leftLim_le le_rfl).trans (P.aggregateCDF_le_size x)
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),ENNReal.toReal_ofReal (sub_nonneg.mpr hL)] at hr
  exact hr

/-- A strict tail containing more than the desired mass has a cut level
strictly above its lower endpoint, with the target inside the level atom. -/
theorem Instance.exists_topRank_cut_level (P : Instance n) {d B : ℝ} (hB : 0<B)
    (hCount : B<P.tailCount d) :
    ∃ a : ℝ, d<a ∧ P.tailCount a≤B ∧ B≤∑ i,(P.law i).real (Ici a) := by
  let k := (n : ℝ)-B
  have hk : k<(n : ℝ) := by dsimp [k]; linarith only [hB]
  have hEventually : ∀ᶠ H in atTop, k<P.aggregateCDF H :=
    P.aggregateCDF_atTop.eventually (eventually_gt_nhds hk)
  obtain ⟨H,hH⟩ := hEventually.exists
  have hd : P.aggregateCDF d<k := by
    rw [P.tailCount_eq_size_sub_aggregateCDF] at hCount
    dsimp [k]
    linarith only [hCount]
  obtain ⟨a,hda,_haH,hLo,hHi⟩ := ProphetSecretary.Analysis.exists_stieltjes_crossing P.aggregateCDF hd hH.le
  refine ⟨a,hda,?_,?_⟩
  · rw [P.tailCount_eq_size_sub_aggregateCDF]
    dsimp [k] at hHi
    linarith only [hHi]
  · rw [P.closedTailCount_eq_size_sub_aggregateCDF_left]
    dsimp [k] at hLo
    linarith only [hLo]

end ProphetSecretary.Model
