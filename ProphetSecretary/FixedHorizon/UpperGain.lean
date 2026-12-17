import ProphetSecretary.FixedHorizon.UpperTail
import ProphetSecretary.FixedHorizon.UpperCount

/-!
# Exact reach gain for the finite-horizon hybrid

The theorem below combines the two policy identities, the count rotation and
the actual independent-clock variance estimate. No tail or pending-execution
hypothesis is supplied by the caller.
-/

open MeasureTheory Set
open ProphetSecretary.Model

namespace ProphetSecretary.FixedHorizon

noncomputable section

variable {n : ℕ}

/-- The unconditional response on the same trajectory, conditional on a
fixed first block and selected coefficient. -/
def branchResponse (P Q : Instance n) (z d s : ℝ) : ℝ :=
  ∫ ω, stop (forced Q z (z+d) s) ω - stop (forced Q z (z-d) s) ω
    ∂P.worldLaw (Measure.dirac ())

/-- On the genuine uniform-clock product, every identity has reach at
least the expected stopping time plus the following signed correction. -/
theorem countRule_quantitative (P Q : Instance n)
    (hQ : Integrable Instance.maximum Q.valuesLaw) (i : Fin n)
    {z d s M : ℝ} (hd : 0 ≤ d) (hz : d < z)
    (hs : s ∈ Icc (0 : ℝ) 1) (hM : 1 ≤ M)
    (hu : s + (1 - (z-d)/(z+d)) ≤ 1) :
    let width := 8 * M * Real.sqrt (n : ℝ)
    let π := countRule Q z d s width
    let ν := (Measure.dirac ()).prod Instance.uniformClock
    (s * branchResponse P Q z d s - (1 - (z-d)/(z+d)) / M^2) / width ≤
      π.reachProbability P ν i - π.meanDuration P ν := by
  let width := 8 * M * Real.sqrt (n : ℝ)
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hroot : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn
  have hw : 8 ≤ width := by
    have h := mul_le_mul hM hroot (by norm_num) (by linarith)
    dsimp only [width]
    linarith
  have hw0 : 0 < width := by linarith
  have htail : (P.worldLaw (Measure.dirac ())).real (countTail n s width) ≤ 1 / M^2 := by
    have h := count_tail_probability P (Measure.dirac ()) hs hw0
    have he : (n : ℝ) / (width / 8)^2 = 1 / M^2 := by
      rw [show width / 8 = M * Real.sqrt (n : ℝ) by dsimp [width]; ring,
        mul_pow, Real.sq_sqrt (by positivity)]
      have hMpos : 0 < M := by linarith
      have hnpos : 0 < (n : ℝ) := by linarith
      field_simp
    exact h.trans_eq he
  have hη : 0 ≤ 1 - (z-d)/(z+d) :=
    sub_nonneg.mpr ((div_le_one (by linarith : 0 < z+d)).mpr (by linarith))
  have htail' := mul_le_mul_of_nonneg_left htail hη
  rw [mul_one_div] at htail'
  dsimp only
  apply (div_le_iff₀ hw0).mpr
  rw [mul_comm _ width]
  exact le_trans (sub_le_sub_left htail' _) (countRule_tail_gain P Q hQ i hd hz hs hw hu)

end

end ProphetSecretary.FixedHorizon
