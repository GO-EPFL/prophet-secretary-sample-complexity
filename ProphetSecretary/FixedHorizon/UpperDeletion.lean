import ProphetSecretary.FixedHorizon.UpperInitial
import ProphetSecretary.FixedHorizon.CompressionLocal

/-!
# Deletion before an early decision

The error from deleting already observed identities is controlled by their
total marginal means. The replacement clock for the candidate never enters
this bound, even if the original empirical instance includes atoms.
-/

open MeasureTheory Set Filter
open scoped Classical
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

def removedMass (P : Instance n) (t : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ j, if u j < t then marginalMeans P j else 0

lemma removedMass_nonnegative (P : Instance n) (t : ℝ) (u : Fin n → ℝ) :
    0 ≤ removedMass P t u := by
  apply Finset.sum_nonneg
  intro j _
  split
  · exact marginalMeans_nonneg P j
  · exact le_rfl

lemma integral_removedMass (P : Instance n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (removedMass P t) (Instance.clocksLaw n) ∧
      (∫ u, removedMass P t u ∂Instance.clocksLaw n) = t * P.totalFirstMoment := by
  let μ := Instance.clocksLaw n
  let E := fun j : Fin n => {u : Fin n → ℝ | u j < t}
  have hE (j : Fin n) : MeasurableSet (E j) :=
    measurableSet_lt (measurable_pi_apply j) measurable_const
  have hprob (j : Fin n) : μ.real (E j) = t := by
    have hmap : MeasurePreserving (fun u : Fin n → ℝ => u j) μ Instance.uniformClock :=
      measurePreserving_eval _ j
    exact (hmap.measureReal_preimage measurableSet_Iio.nullMeasurableSet).trans
      (Instance.uniformClock_probability_lt ht.1 ht.2)
  let f := fun j : Fin n => (E j).indicator (fun _ => marginalMeans P j)
  have hI (j : Fin n) : Integrable (f j) μ :=
    (integrable_const _).indicator (hE j)
  change Integrable (fun u => ∑ j, f j u) μ ∧ (∫ u, ∑ j, f j u ∂μ) = _
  refine ⟨integrable_finsetSum _ (fun j _ => hI j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hI j), Instance.totalFirstMoment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [f]
  rw [integral_indicator_const _ (hE j), hprob, smul_eq_mul]
  rfl

def zeroBefore (P : Instance n) (t : ℝ) (u : Fin n → ℝ) : Instance n where
  law j := if u j < t then Measure.dirac 0 else P.law j
  probability j := by split <;> infer_instance
  nonnegative j := by
    split
    · simp
    · exact P.nonnegative j

lemma zeroBefore_integrable (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ) (u : Fin n → ℝ) : Integrable Instance.maximum (zeroBefore P t u).valuesLaw := by
  apply Instance.integrable_maximum
  intro j
  unfold zeroBefore
  dsimp only
  split
  · exact integrable_dirac (a := (0 : ℝ)) (f := fun x : ℝ => x) (by simp)
  · exact P.integrable_maximum_iff.mp hP j

lemma zeroBefore_error (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (t : ℝ) (u : Fin n → ℝ) (i : Fin n) (b : ℝ) :
    stopLoss (P.law i) b ≤ stopLoss ((zeroBefore P t u).law i) b +
      if u i < t then marginalMeans P i else 0 := by
  by_cases hi : u i < t
  · have hiP := P.integrable_maximum_iff.mp hP i
    let a := max 0 ((0:ℝ)-b)
    have h := integral_mono_ae (integrable_stopLoss _ hiP b)
      ((integrable_const a).add hiP) (by
        filter_upwards [P.nonnegative i] with x hx
        change max 0 (x-b) ≤ a+x
        exact max_le (add_nonneg (le_max_left _ _) hx)
          (by unfold a; linarith only [le_max_right 0 ((0:ℝ)-b)]))
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const a) hiP] at h
    simpa [zeroBefore, hi, stopLoss, marginalMeans, a] using h
  · simp [zeroBefore,hi]

theorem deleted_threshold (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {z : ℝ} (hz : 0 ≤ z) (u : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    initial P z i ≤ optimalScalarValue (P.restrictTo (otherUnseen u i t)) 1 z +
      removedMass P t u := by
  let Q := zeroBefore P t u
  let A := Finset.univ.erase i
  let B := Finset.univ.filter (fun j => t ≤ u j)
  let cost := fun j => if u j < t then marginalMeans P j else 0
  have hQ := zeroBefore_integrable P hP t u
  have hc (j : Fin n) : 0 ≤ cost j := by
    unfold cost
    split
    · exact marginalMeans_nonneg P _
    · exact le_rfl
  have hzero (j : Fin n) (hj : j ∉ B) : Q.law j = Measure.dirac 0 := by
    have h : u j < t := lt_of_not_ge (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    simp [Q, zeroBefore, h]
  have hsub : A ∩ B = otherUnseen u i t := by
    ext j
    simp [A,B,otherUnseen]
  have hsame : Q.restrictTo (otherUnseen u i t) = P.restrictTo (otherUnseen u i t) := by
    apply Instance.eq_of_law_eq
    funext j
    have hmem : stateEmbedding (otherUnseen u i t) j ∈ otherUnseen u i t :=
      (otherUnseen u i t).orderEmbOfFin_mem rfl j
    have h := (Finset.mem_filter.mp hmem).2
    change Q.law (stateEmbedding (otherUnseen u i t) j) = _
    simp only [Q, zeroBefore, if_neg (not_lt.mpr h)]
    rfl
  have hstep := (P.restrictTo A).optimalScalarValue_le_of_stopLoss_error (Q.restrictTo A)
    (P.restrictTo_integrable_maximum _ hP) (Q.restrictTo_integrable_maximum _ hQ)
    (fun j => cost (stateEmbedding A j)) (fun _ => hc _)
    (fun _ b => zeroBefore_error P hP t u _ b) zero_lt_one hz
  rw [Q.optimalScalarValue_restrictTo_inter_of_zero A B hQ hzero zero_le_one hz,
      hsub, hsame, one_mul, sum_stateEmbedding] at hstep
  exact hstep.trans (add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun j _ _ => hc j)))

lemma removedMass_mono (P : Instance n) (u : Fin n → ℝ) :
    Monotone (fun t => removedMass P t u) := by
  intro t r htr
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact marginalMeans_nonneg _ _ | linarith

end

end ProphetSecretary.FixedHorizon
