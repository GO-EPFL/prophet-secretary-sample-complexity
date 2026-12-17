import ProphetSecretary.Statistics.IndependentKeySamplerWork
import ProphetSecretary.Statistics.ScalarKeyAccuracy
import ProphetSecretary.Statistics.ScalarPlannerWork
import ProphetSecretary.Statistics.SixSamplePreparedExecution
import ProphetSecretary.Analysis.SixSampleInvariantWork
import ProphetSecretary.Analysis.SixSampleValueMap

/-! # The counted empirical independent-key planner -/

open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ} {k : Fin n → ℕ} {K : Type*}

def countedScalarKeyRecursion [Field K] [LinearOrder K]
    (rows : Vector (List K) n) (p : Fin n → K) :
    CountedPlannerRecursion (ScalarPlannerListState n K) (ScalarPlannerFrame n K)
      ((Fin n → K) × (Fin n → K)) (PlannerListOutput n K) K where
  prepare x :=
    let q := countedScalarPlannerFrame p x
    (⟨q.1,q.1.active.isEmpty,q.1.emptyValue,q.1.offset,1/4⟩,q.2)
  sample q s := countedIndependentKeySampler p q.active s
  child := countedScalarPlannerChild
  payoff _ o a :=
    let q := countedScalarPlannerPayoff rows p o (max 0 a)
    (q.1,q.2+3)

def scalarKeyValid (x : ScalarPlannerListState n K) : Prop :=
  x.1.Nodup ∧ x.1.Pairwise (·≤·)

def scalarKeyPrimitiveBound (n m : ℕ) : ℕ := 200*(n+m+1)

lemma countedScalarKeyRecursion_child_valid [Field K] [LinearOrder K]
    (rows : Vector (List K) n) (p : Fin n → K) (x : ScalarPlannerListState n K)
    (hx : scalarKeyValid x) (s : (Fin n → K) × (Fin n → K)) :
    scalarKeyValid ((countedScalarKeyRecursion rows p).toRecursion.child x
      ((countedScalarKeyRecursion rows p).toRecursion.sample x s)) := by
  have hN := countedScalarPlannerFrame_active_nodup p x hx.1
  have hS : (countedScalarPlannerFrame p x).1.active.Pairwise (·≤·) := by
    change (countedPlannerActive p x.1).1.Pairwise (·≤·)
    rw [countedPlannerActive_value]
    exact hx.2.filter _
  exact ⟨countedIndependentKeySampler_nodup p _ hN s,countedIndependentKeySampler_sorted p _ hS s⟩

theorem countedScalarKeyEstimate_work [Field K] [LinearOrder K]
    (rows : Vector (List K) n) (p : Fin n → K) (m : ℕ) (hRows : ∀ i,(rows.get i).length≤m)
    (r : ℕ) (x : ScalarPlannerListState n K) (hx : scalarKeyValid x)
    (t : SixSampleTree ((Fin n → K) × (Fin n → K)) r) :
    ((countedScalarKeyRecursion rows p).sixEstimate r x t).2≤
      100*(scalarKeyPrimitiveBound n m+1)*sixSampleTreeWork r t := by
  let D := countedScalarKeyRecursion rows p
  rw [CountedPlannerRecursion.sixEstimate_eq_counted]
  apply countedSixSampleEstimate_work_valid _ _ _ _ scalarKeyValid _
  · intro z hz
    have h := countedScalarPlannerFrame_work p z hz.1
    change (countedScalarPlannerFrame p z).2≤scalarKeyPrimitiveBound n m
    unfold scalarKeyPrimitiveBound
    omega
  · intro z hz s
    have ha : (countedScalarPlannerFrame p z).1.active.length≤n := by
      have hLen := Finset.card_le_univ z.1.toFinset
      rw [List.toFinset_card_of_nodup hz.1,Fintype.card_fin] at hLen
      exact (countedPlannerActive_length p z.1).trans hLen
    have h := countedIndependentKeySampler_work p (countedScalarPlannerFrame p z).1.active s
    change (countedIndependentKeySampler p (countedScalarPlannerFrame p z).1.active s).2+10≤scalarKeyPrimitiveBound n m
    unfold scalarKeyPrimitiveBound
    omega
  · exact countedScalarKeyRecursion_child_valid rows p
  · intro z hz s a
    have hN := countedIndependentKeySampler_nodup p (countedScalarPlannerFrame p z).1.active
      (countedScalarPlannerFrame_active_nodup p z hz.1) s
    have h := countedScalarPlannerPayoff_work rows m hRows p
      (countedIndependentKeySampler p (countedScalarPlannerFrame p z).1.active s).1 hN (max 0 a)
    change (countedScalarPlannerPayoff rows p
      (countedIndependentKeySampler p (countedScalarPlannerFrame p z).1.active s).1 (max 0 a)).2+3≤scalarKeyPrimitiveBound n m
    unfold scalarKeyPrimitiveBound
    omega
  · exact hx

private lemma keySample_interpret (y : (i : Fin n) → Fin (k i) → ℝ)
    (p : Fin n → ℝ) (hp : p=plannerPositiveProbability y) (x : ScalarPlannerListState n ℝ)
    (hx : scalarKeyValid x) (s : IndependentKeySeed n) :
    plannerListOutputToSet (countedIndependentKeySampler p (countedScalarPlannerFrame p x).1.active s).1=
      (scalarKeyRecursion y).sample (scalarPlannerListInterpret x) s := by
  have hN := countedScalarPlannerFrame_active_nodup p x hx.1
  have hS : (countedScalarPlannerFrame p x).1.active.Pairwise (·≤·) := by
    change (countedPlannerActive p x.1).1.Pairwise (·≤·)
    rw [countedPlannerActive_value]
    exact hx.2.filter _
  rw [countedIndependentKeySampler_value p _ hN hS]
  change independentKeyTransition (countedPlannerActive p x.1).1.toFinset p s.1 s.2=_
  rw [countedPlannerActive_toFinset,hp]
  rfl

private lemma keyPayoff_interpret (y : (i : Fin n) → Fin (k i) → ℝ)
    (p : Fin n → ℝ) (hp : p=plannerPositiveProbability y) (o : PlannerListOutput n ℝ)
    (hO : o.2.2.Nodup) (a : ℝ) :
    (countedScalarPlannerPayoff (plannerStoredRows y) p o (max 0 a)).1=
      scalarKeyPayoff y (plannerListOutputToSet o) a := by
  have hw : (countedPlannerWeight p (countedPlannerActive p o.2.2).1).1=scalarPlannerWeight y o.2.2.toFinset := by
    rw [countedPlannerWeight_toFinset _ _ (countedPlannerActive_nodup p _ hO),countedPlannerActive_toFinset,hp]
    rfl
  cases hi : o.1 with
  | none => simp [countedScalarPlannerPayoff,scalarKeyPayoff,scalarPlannerPayoff,plannerListOutputToSet,hi]
  | some i =>
    simp only [countedScalarPlannerPayoff,scalarKeyPayoff,scalarPlannerPayoff,plannerListOutputToSet,hi,
      plannerStoredRows_get,countedPlannerExcess_ofFn,hw]

theorem countedScalarKeyEstimate_value (y : (i : Fin n) → Fin (k i) → ℝ)
    (p : Fin n → ℝ) (hp : p=plannerPositiveProbability y)
    (r : ℕ) (x : ScalarPlannerListState n ℝ) (hx : scalarKeyValid x)
    (t : SixSampleTree (IndependentKeySeed n) r) :
    ((countedScalarKeyRecursion (plannerStoredRows y) p).sixEstimate r x t).1=
      sixSampleEstimate (scalarKeyRecursion y) r (scalarPlannerListInterpret x) t := by
  rw [CountedPlannerRecursion.sixEstimate_value]
  have ht := sixSampleEstimate_valueMap (RingHom.id ℝ)
    (countedScalarKeyRecursion (plannerStoredRows y) p).toRecursion (scalarKeyRecursion y)
    scalarPlannerListInterpret id scalarKeyValid
  have h := ht (by
      intro z _
      exact countedScalarPlannerFrame_empty y p hp z)
    (by intros; rfl)
    (by
      intro z hz
      change (scalarPlannerDurationWeight (scalarPlannerListInterpret z)*scalarPlannerTime (scalarPlannerListInterpret z))/
        (countedScalarPlannerFrame p z).1.weight=_
      rw [countedScalarPlannerFrame_weight y p hp z hz.1]
      rfl)
    (by
      intro z hz s
      simp only [id_eq]
      rw [←keySample_interpret y p hp z hz s]
      rfl)
    (countedScalarKeyRecursion_child_valid (plannerStoredRows y) p)
    (by
      intro z hz s a
      simp only [id_eq,RingHom.id_apply]
      rw [←keySample_interpret y p hp z hz s]
      exact keyPayoff_interpret y p hp _
        (countedIndependentKeySampler_nodup p _ (countedScalarPlannerFrame_active_nodup p z hz.1) s) a)
    r x t hx
  simpa only [RingHom.id_apply,sixSampleTreeMap_id] using h

end ProphetSecretary.Statistics
