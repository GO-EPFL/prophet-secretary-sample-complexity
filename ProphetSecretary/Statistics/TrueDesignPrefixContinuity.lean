import ProphetSecretary.Statistics.TrueDesignResidual
import ProphetSecretary.Statistics.ResidualEnvelopeContinuity

/-! # Scalar continuity and increments of chronological prefix envelopes -/

open MeasureTheory
open scoped BigOperators Classical

namespace ProphetSecretary.Statistics
variable {n : ℕ}

lemma prefixSum_sub_div (u f g : Fin n → ℝ) (d : ℝ) (j : Option (Fin n)) :
    prefixSum u (fun i => (f i-g i)/d) j=(prefixSum u f j-prefixSum u g j)/d := by
  cases j with
  | none => simp only [prefixSum,div_eq_mul_inv,Finset.sum_mul,Finset.sum_sub_distrib,sub_mul]
  | some j =>
    simp only [prefixSum]
    calc
      _ = ∑ i : Fin n,((if u i≤u j then f i else 0)-(if u i≤u j then g i else 0))/d := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      _ = _ := by simp only [div_eq_mul_inv,Finset.sum_mul,Finset.sum_sub_distrib,sub_mul]

lemma abs_prefixEnvelope_sub_le_normalized (u f g : Fin n → ℝ) {d : ℝ} (hd : 0<d) :
    |prefixEnvelope u f-prefixEnvelope u g|≤d*prefixEnvelope u (fun i => (f i-g i)/d) := by
  have hdiff (j : Option (Fin n)) : |prefixSum u f j-prefixSum u g j|≤d*prefixEnvelope u (fun i => (f i-g i)/d) := by
    have h := le_prefixEnvelope u (fun i => (f i-g i)/d) j
    rw [prefixSum_sub_div,abs_div,abs_of_pos hd] at h
    exact ((div_le_iff₀ hd).mp h).trans_eq (mul_comm _ _)
  have hfg : prefixEnvelope u f≤prefixEnvelope u g+d*prefixEnvelope u (fun i => (f i-g i)/d) := by
    apply Finset.sup'_le
    intro j _
    nlinarith [abs_sub_abs_le_abs_sub (prefixSum u f j) (prefixSum u g j),le_prefixEnvelope u g j,hdiff j]
  have hgf : prefixEnvelope u g≤prefixEnvelope u f+d*prefixEnvelope u (fun i => (f i-g i)/d) := by
    apply Finset.sup'_le
    intro j _
    have h := abs_sub_abs_le_abs_sub (prefixSum u g j) (prefixSum u f j)
    rw [abs_sub_comm] at h
    nlinarith [le_prefixEnvelope u f j,hdiff j]
  rw [abs_le]
  constructor <;> linarith

lemma continuous_prefixEnvelope {f : ℝ → Fin n → ℝ} (u : Fin n → ℝ)
    (hf : ∀ i,Continuous fun z => f z i) : Continuous (fun z => prefixEnvelope u (f z)) := by
  unfold prefixEnvelope
  apply Continuous.finset_sup'_apply ⟨none,Finset.mem_univ _⟩
  intro j _
  cases j with
  | none => exact (continuous_finsetSum _ (fun i _ => hf i)).abs
  | some j =>
    apply Continuous.abs
    apply continuous_finsetSum
    intro i _
    split_ifs
    · exact hf i
    · exact continuous_const

end ProphetSecretary.Statistics

namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.continuous_clampedResidualPrefixEnvelope (Q P : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (hP : Integrable Instance.maximum P.valuesLaw)
    (u : Fin n → ℝ) : Continuous (fun z : ℝ => Q.residualPrefixEnvelope P 1 (max 0 z) u) := by
  apply ProphetSecretary.Statistics.continuous_prefixEnvelope
  intro i
  exact ((positivePremium_continuous (Q.law i) (Q.integrable_maximum_iff.mp hQ i) 1).comp
    (Q.continuous_clampedContinuationAtArrival hQ (fun _ => 0) u i)).sub
    ((positivePremium_continuous (P.law i) (P.integrable_maximum_iff.mp hP i) 1).comp
    (Q.continuous_clampedContinuationAtArrival hQ (fun _ => 0) u i))

end ProphetSecretary.Model
