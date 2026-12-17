import ProphetSecretary.Statistics.ScalarKeyCommonHeight
import ProphetSecretary.Statistics.BinaryKeyEmpiricalWork
import ProphetSecretary.Statistics.BinaryKeyPlannerGuarantee

/-!
# Common-denominator bounds for the actual binary weighted nodes

Exact value interpretation transfers the rational denominator theorem to
the canonical binary outputs used by the independent-key query program.
The final multiplication by the empirical weight is separate from these
weighted node values.
-/
namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n : ℕ} {k : Fin n→ℕ}

def binaryKeyEmpiricalProbabilities (y : (i : Fin n)→Fin (k i)→BinaryRational) : Fin n→BinaryRational :=
  plannerProbabilityRead (countedBinaryPlannerProbabilities (plannerStoredRows y)).1

lemma binaryKeyEmpiricalProbabilities_value (y : (i : Fin n)→Fin (k i)→BinaryRational) (i : Fin n) :
    (binaryKeyEmpiricalProbabilities y i).value=keyEmpiricalProbabilities (fun i j => (y i j).value) i := by
  have hCast := plannerProbabilityRead_valueMap BinaryRational.valueHom BinaryRational.value_strictMono
    (plannerStoredRows y) i
  rw [plannerStoredRows_valueMap] at hCast
  exact (congrArg BinaryRational.value (countedBinaryPlannerProbabilities_value (plannerStoredRows y) i)).trans hCast.symm

lemma binaryKeyWeightedEstimate_value (y : (i : Fin n)→Fin (k i)→BinaryRational)
    (b R : ℕ) (x : ScalarPlannerListState n BinaryRational)
    (t : SixSampleTree (IndependentKeyFairSeed n b) R) :
    ((binaryKeyEmpiricalRecursion (plannerStoredRows y) (binaryKeyEmpiricalProbabilities y) b).canonicalSixEstimate R x t).1.value=
      ((countedScalarKeyRecursion (plannerStoredRows (fun i j => (y i j).value))
        (keyEmpiricalProbabilities (fun i j => (y i j).value))).sixEstimate R
          (scalarPlannerStateValueMap BinaryRational.value x)
          (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) R t)).1 := by
  rw [binaryKeyEmpiricalRecursion_value,plannerStoredRows_valueMap]
  rw [show (fun i => (binaryKeyEmpiricalProbabilities y i).value)=
    keyEmpiricalProbabilities (fun i j => (y i j).value) from funext (binaryKeyEmpiricalProbabilities_value y)]

theorem binaryKeyWeightedEstimate_commonDenominator (y : (i : Fin n)→Fin (k i)→BinaryRational)
    (b R : ℕ) (x : ScalarPlannerListState n BinaryRational) (hx : x.1.Nodup)
    (t : SixSampleTree (IndependentKeyFairSeed n b) R) :
    let yQ := fun i j => (y i j).value
    let D := keyCommonDenominator (plannerStoredRows yQ) (keyEmpiricalProbabilities yQ) x.2.1.value x.2.2.value b R
    0<D ∧ DenominatorDivides
      ((binaryKeyEmpiricalRecursion (plannerStoredRows y) (binaryKeyEmpiricalProbabilities y) b).canonicalSixEstimate R x t).1.value
      (D^(R+1)) := by
  have h := countedScalarKeyEstimate_commonDenominator (fun i j => (y i j).value) b R
    (scalarPlannerStateValueMap BinaryRational.value x) hx t
  refine ⟨h.1,?_⟩
  rw [binaryKeyWeightedEstimate_value]
  exact h.2

/-- The normalized numerator and denominator of every actual binary weighted
output have bit length polynomial in the input size and recursion depth. -/
theorem binaryKeyWeightedEstimate_polynomialDepthHeight (y : (i : Fin n)→Fin (k i)→BinaryRational)
    (m Y P U Z b R : ℕ) (hk : ∀ i,k i≤m) (hm : m≤2^P)
    (hY : ∀ i j,RationalHeight (y i j).value Y) (hcap : ∀ i j,(y i j).value≤1)
    (x : ScalarPlannerListState n BinaryRational) (hx : x.1.Nodup)
    (hu : RationalHeight x.2.1.value U) (hz : RationalHeight x.2.2.value Z)
    (t : SixSampleTree (IndependentKeyFairSeed n b) R) :
    RationalHeight
      ((binaryKeyEmpiricalRecursion (plannerStoredRows y) (binaryKeyEmpiricalProbabilities y) b).canonicalSixEstimate R x t).1.value
      ((R+1)*keyDenominatorHeight n m Y P (2*P) U Z b R+R+3) := by
  rw [binaryKeyWeightedEstimate_value]
  exact countedScalarKeyEstimate_polynomialDepthHeight (fun i j => (y i j).value) m Y P U Z b R
    hk hm hY hcap (scalarPlannerStateValueMap BinaryRational.value x) hx hu hz t

theorem binaryKeyWeightedEstimate_polynomialDepthWidth (y : (i : Fin n)→Fin (k i)→BinaryRational)
    (m Y P U Z b R : ℕ) (hk : ∀ i,k i≤m) (hm : m≤2^P)
    (hY : ∀ i j,RationalHeight (y i j).value Y) (hcap : ∀ i j,(y i j).value≤1)
    (x : ScalarPlannerListState n BinaryRational) (hx : x.1.Nodup)
    (hu : RationalHeight x.2.1.value U) (hz : RationalHeight x.2.2.value Z)
    (t : SixSampleTree (IndependentKeyFairSeed n b) R) :
    ((binaryKeyEmpiricalRecursion (plannerStoredRows y) (binaryKeyEmpiricalProbabilities y) b).canonicalSixEstimate R x t).1.storage.width≤
      ((R+1)*keyDenominatorHeight n m Y P (2*P) U Z b R+R+3)+1 :=
  BinaryRational.storage_width _ _
    (binaryKeyWeightedEstimate_polynomialDepthHeight y m Y P U Z b R hk hm hY hcap x hx hu hz t)

end ProphetSecretary.Statistics
