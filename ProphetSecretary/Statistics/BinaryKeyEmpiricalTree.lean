import ProphetSecretary.Statistics.BinaryIndependentKeySampler
import ProphetSecretary.Statistics.BinaryEmpiricalTree
import ProphetSecretary.Statistics.BinaryScalarKeyPlanner
import ProphetSecretary.Statistics.CanonicalSixSampleTree

/-! # Binary callbacks for the independent-key six-sample tree -/

open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

variable {n : ℕ}

def countedBinaryIndependentKeyFairSeed (b : ℕ) (s : IndependentKeyFairSeed n b) :
    ((Fin n → BinaryRational) × (Fin n → BinaryRational)) × ℕ :=
  let coin := Vector.ofFn (fun i : Fin n => countedBinaryFairCoordinate b (s.1 i))
  let key := Vector.ofFn (fun i : Fin n => countedBinaryFairCoordinate b (s.2 i))
  ((fun i => (coin.get i).1,fun i => (key.get i).1),
    (∑ i : Fin n,(coin.get i).2)+(∑ i : Fin n,(key.get i).2)+10*n+3)

private lemma binaryKeyGet {A : Type*} (f : Fin n → A) (i : Fin n) : (Vector.ofFn f).get i=f i := by simp [Vector.get]

lemma countedBinaryIndependentKeyFairSeed_value (b : ℕ) (s : IndependentKeyFairSeed n b) :
    (countedBinaryIndependentKeyFairSeed b s).1=binaryScalarKeySeed b s := by
  simp only [countedBinaryIndependentKeyFairSeed,binaryKeyGet,binaryScalarKeySeed,keyMapSeed]
  rfl

def binaryKeyFairSeedWorkBound (n b : ℕ) : ℕ := 2*n*(2*b+100*(b+2)^3+5)+10*n+3

lemma countedBinaryIndependentKeyFairSeed_work (b : ℕ) (s : IndependentKeyFairSeed n b) :
    (countedBinaryIndependentKeyFairSeed b s).2≤binaryKeyFairSeedWorkBound n b := by
  have h₁ := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => countedBinaryFairCoordinate_work b (s.1 i))
  have h₂ := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => countedBinaryFairCoordinate_work b (s.2 i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h₁ h₂
  simp only [countedBinaryIndependentKeyFairSeed,binaryKeyGet,binaryKeyFairSeedWorkBound]
  rw [Nat.mul_assoc]
  omega

def binaryKeyEmpiricalRecursion (rows : Vector (List BinaryRational) n) (p : Fin n → BinaryRational) (b : ℕ) :
    CountedPlannerRecursion (ScalarPlannerListState n BinaryRational) (ScalarPlannerFrame n BinaryRational)
      (IndependentKeyFairSeed n b) (PlannerListOutput n BinaryRational) BinaryRational where
  prepare x :=
    let q := countedBinaryPlannerFrame p x
    (⟨q.1,q.1.active.isEmpty,q.1.emptyValue,q.1.offset,1/4⟩,q.2+3)
  sample q seed :=
    let u := countedBinaryIndependentKeyFairSeed b seed
    let o := countedBinaryIndependentKeySampler p q.active u.1
    (o.1,u.2+o.2+3)
  child := countedBinaryPlannerChild
  payoff _ o a :=
    let pos := BinaryRational.countedOperation .maximum 0 a
    let pay := countedBinaryPlannerPayoff rows p o pos.1
    (pay.1,pos.2+pay.2+3)

lemma binaryKeyEmpiricalRecursion_estimate_value (rows : Vector (List BinaryRational) n)
    (p : Fin n → BinaryRational) (b r : ℕ) (x : ScalarPlannerListState n BinaryRational)
    (t : SixSampleTree (IndependentKeyFairSeed n b) r) :
    ((binaryKeyEmpiricalRecursion rows p b).sixEstimate r x t).1=(countedBinaryScalarKeyEstimate rows p b r x t).1 := by
  unfold countedBinaryScalarKeyEstimate
  rw [CountedPlannerRecursion.sixEstimate_value,CountedPlannerRecursion.sixEstimate_value]
  have h := sixSampleEstimate_valueMap (RingHom.id BinaryRational)
    (binaryKeyEmpiricalRecursion rows p b).toRecursion (countedScalarKeyRecursion rows p).toRecursion
    id (binaryScalarKeySeed b) (fun _ => True)
  have ht := h (by
      intros
      simp only [binaryKeyEmpiricalRecursion,countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
        countedBinaryPlannerFrame_value,id_eq])
    (by
      intros
      simp only [binaryKeyEmpiricalRecursion,countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
        countedBinaryPlannerFrame_value,RingHom.id_apply,id_eq])
    (by
      intros
      simp only [binaryKeyEmpiricalRecursion,countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
        countedBinaryPlannerFrame_value,RingHom.id_apply,id_eq])
    (by
      intros
      simp only [binaryKeyEmpiricalRecursion,countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
        countedBinaryPlannerFrame_value,countedBinaryIndependentKeyFairSeed_value,
        countedBinaryIndependentKeySampler_value,countedBinaryPlannerChild_value,id_eq])
    (by intros; trivial)
    (by
      intros
      simp only [binaryKeyEmpiricalRecursion,countedScalarKeyRecursion,CountedPlannerRecursion.toRecursion,
        countedBinaryPlannerFrame_value,countedBinaryIndependentKeyFairSeed_value,
        countedBinaryIndependentKeySampler_value,countedBinaryPlannerPayoff_value,
        BinaryRational.countedOperation_value,BinaryRational.applyOperation,RingHom.id_apply,id_eq])
    r x t trivial
  exact ht

lemma binaryKeyEmpiricalRecursion_value (rows : Vector (List BinaryRational) n)
    (p : Fin n → BinaryRational) (b r : ℕ) (x : ScalarPlannerListState n BinaryRational)
    (t : SixSampleTree (IndependentKeyFairSeed n b) r) :
    ((binaryKeyEmpiricalRecursion rows p b).canonicalSixEstimate r x t).1.value=
      ((countedScalarKeyRecursion (plannerRowsValueMap BinaryRational.value rows) (fun i => (p i).value)).sixEstimate
        r (scalarPlannerStateValueMap BinaryRational.value x)
        (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) r t)).1 := by
  rw [CountedPlannerRecursion.canonicalSixEstimate_value,binaryKeyEmpiricalRecursion_estimate_value,
    countedBinaryScalarKeyEstimate_value]

end ProphetSecretary.Statistics
