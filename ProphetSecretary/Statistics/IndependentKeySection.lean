import ProphetSecretary.Statistics.IndependentKeyNull
import ProphetSecretary.Probability.MinimumUniform

/-!
# Coordinate sections of the independent-key transition

Fixing a candidate key leaves a product of two-dimensional coin/key
rectangles at the other identities.
-/

open MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace ProphetSecretary.Statistics
open ProphetSecretary.Model ProphetSecretary.Probability

variable {n : ℕ}

def keySectionCoordinate (A B : Finset (Fin n)) (p : Fin n → ℝ) (i j : Fin n) (s : ℝ) : Set (ℝ × ℝ) :=
  if j=i then Iic (plannerMembershipProbability (p i)) ×ˢ univ
  else if j∈B then univ ×ˢ Iio s
  else if j∈A then Ioi (plannerMembershipProbability (p j)) ×ˢ Ioi s
  else univ

lemma measurableSet_keySectionCoordinate (A B : Finset (Fin n)) (p : Fin n → ℝ) (i j : Fin n) (s : ℝ) :
    MeasurableSet (keySectionCoordinate A B p i j s) := by
  unfold keySectionCoordinate
  split_ifs <;> measurability

noncomputable def keySectionProbability (A B : Finset (Fin n)) (p : Fin n → ℝ) (i j : Fin n) (s : ℝ) : ℝ :=
  if j=i then plannerMembershipProbability (p i)
  else if j∈B then s
  else if j∈A then (1-plannerMembershipProbability (p j))*(1-s)
  else 1

lemma keySectionCoordinate_probability (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j) (i j : Fin n) (hi : i∈A) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    (Instance.uniformClock.prod Instance.uniformClock).real (keySectionCoordinate A B p i j s)=
      keySectionProbability A B p i j s := by
  have hLow (a : ℝ) (ha : a∈Icc (0:ℝ) 1) : Instance.uniformClock.real (Iic a)=a := by
    rw [uniformClock_lowerCDF,min_eq_left ha.2,max_eq_left ha.1]
  have hTail (a : ℝ) (ha : a∈Icc (0:ℝ) 1) : Instance.uniformClock.real (Ioi a)=1-a := by
    rw [Measure.real,uniformClock_tail ha.1,ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]
  unfold keySectionCoordinate keySectionProbability
  split_ifs with hji hjB hjA
  · rw [measureReal_prod_prod,hLow _ (plannerMembershipProbability_mem (hp i hi))]
    simp
  · rw [measureReal_prod_prod,uniformClock_open_lower hs]
    simp
  · rw [measureReal_prod_prod,hTail _ (plannerMembershipProbability_mem (hp j hjA)),hTail _ hs]
  · simp

lemma keySection_probability (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j) (i : Fin n) (hi : i∈A) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    (Measure.pi fun _ : Fin n => Instance.uniformClock.prod Instance.uniformClock).real
      (univ.pi (fun j => keySectionCoordinate A B p i j s))=
        ∏ j : Fin n, keySectionProbability A B p i j s := by
  change ((Measure.pi fun _ : Fin n => Instance.uniformClock.prod Instance.uniformClock)
    (univ.pi (fun j => keySectionCoordinate A B p i j s))).toReal=_
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun j _ => keySectionCoordinate_probability A B p hp i j hi hs)

end ProphetSecretary.Statistics
