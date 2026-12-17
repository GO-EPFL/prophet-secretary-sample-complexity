import ProphetSecretary.Model.FiniteNearCritical
import ProphetSecretary.Model.FiniteDurationResponse
import ProphetSecretary.Analysis.ReciprocalRank

/-!
# Finite critical inputs with a uniform duration response

The near-minimizers remain finite and bounded. Their gaps have an
explicit reciprocal-index upper bound. Applying the finite response
lemma gives centered marginal scores with a common information bound
and a positive duration derivative, as required in `prop:critical-input`.
-/

open MeasureTheory Set Filter
open scoped Classical Topology
namespace ProphetSecretary.Model
open ProphetSecretary.Probability

/-- The complete finite critical-input construction. The last integral
is the duration score of the canonical base optimizer; the score may
use offers arriving after that optimizer stops. -/
theorem exists_finite_critical_duration_family :
    ∃ (sizes : ℕ → ℕ) (P : ∀ j,Instance (sizes j)) (w : ℕ → ℝ)
      (g : ∀ j,Fin (sizes j) → ℝ → ℝ) (I b : ℝ),0<I ∧ 0<b ∧
      (∀ j i,∀ᵐ x ∂(P j).law i,x≤1) ∧ (∀ j,1/4≤(P j).expectedMaximum) ∧
      (∀ j,w j∈Icc (1/8:ℝ) (7/8)) ∧
      (∀ j i,Measurable (g j i)) ∧ (∀ j i x,|g j i x|≤1) ∧
      (∀ j i,(∫ x,g j i x ∂(P j).law i)=0) ∧
      (∀ j,information (P j).law (g j)≤I) ∧
      (∀ j,b≤∫ ω : World (sizes j) Unit,
        completeScore (g j) ω.1*((P j).canonicalRule (w j) (1-w j)).stoppingTime
          () Finset.univ ω.1 ω.2.1 ∂(P j).worldLaw (Measure.dirac ())) ∧
      (∀ j,normalizedScalarGap (P j) (w j)<1/(100*((j:ℝ)+1))) ∧
      Tendsto (fun j => normalizedScalarGap (P j) (w j)) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨d0,I,b,hd0,hI,hb,hResponse⟩ := finite_duration_response_nonzero 1 (1/4) (1/8)
    (by norm_num) (by norm_num) (by norm_num)
  let ε : ℕ → ℝ := fun j => min (d0/2) (1/(100*((j:ℝ)+1)))
  have hε (j : ℕ) : 0<ε j := by dsimp only [ε]; positivity
  have hεSmall (j : ℕ) : ε j≤1/100 := by
    have h := min_le_right (d0/2) (1/(100*((j:ℝ)+1)))
    have hRec : 1/(100*((j:ℝ)+1))≤1/100 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [(show (0:ℝ)≤(j:ℝ) from Nat.cast_nonneg j)])
    exact h.trans hRec
  have hEach := fun j => exists_finite_nearCritical_instance (hε j) (hεSmall j)
  choose sizes P w hCap hMean hW hGap using hEach
  have hW' (j : ℕ) : w j∈Icc (1/8:ℝ) (1-1/8) := by
    constructor
    · exact (hW j).1
    · linarith only [(hW j).2]
  have hSmall (j : ℕ) : normalizedScalarGap (P j) (w j)≤d0 := by
    have he : ε j≤d0/2 := min_le_left _ _
    exact (hGap j).le.trans (he.trans (by linarith only [hd0]))
  have hDirections := fun j => hResponse (sizes j) (P j) (hCap j) (w j) (hW' j) (hMean j) (hSmall j)
  choose g hg hgb hgm hInfo hDur using hDirections
  have hRate (j : ℕ) : normalizedScalarGap (P j) (w j)<1/(100*((j:ℝ)+1)) :=
    (hGap j).trans_le (min_le_right _ _)
  refine ⟨sizes,P,w,g,I,b,hI,hb,hCap,hMean,hW,hg,hgb,hgm,hInfo,?_,hRate,?_⟩
  · intro j
    exact hDur j
  · have hLimit : Tendsto (fun j : ℕ => 1/(100*((j:ℝ)+1))) atTop (𝓝 (0:ℝ)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using ProphetSecretary.Analysis.reciprocal_rank_tendsto_zero 100
    apply squeeze_zero _ (fun j => (hRate j).le) hLimit
    intro j
    exact normalizedScalarGap_nonnegative (P j) ((P j).integrable_maximum_of_bounded (hCap j))
      ⟨by linarith only [(hW j).1],by linarith only [(hW j).2]⟩

end ProphetSecretary.Model
