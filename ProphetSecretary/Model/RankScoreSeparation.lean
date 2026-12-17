import ProphetSecretary.Model.RankScoreProphet
import ProphetSecretary.Model.SingleMeanGap

/-!
# A finite prophet score bounded away from zero

The one-identity comparison separates the maximum from the largest
mean. An upper rank segment recovers this separation using centered
scores with an explicit information budget.
-/

open MeasureTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Model
variable {n : ℕ}

lemma Instance.size_positive_of_expectedMaximum_positive (P : Instance n)
    (hM : 0<P.expectedMaximum) : 0<n := by
  by_contra hn
  have hn0 : n=0 := by omega
  subst n
  have hZero := P.expectedMaximum_le_of_bounded (H := 0) le_rfl (fun i => Fin.elim0 i)
  linarith only [hM,hZero]

/-- The constants in the response construction are fixed before the
instance and its number of identities. -/
theorem Instance.exists_rankScore_prophet_separation (P : Instance n) {H μ w b B : ℝ}
    (hH : 0<H) (hμ : 0<μ) (hcap : ∀ i,∀ᵐ x ∂P.law i,x≤H)
    (hMax : μ≤P.expectedMaximum) (hw : w∈Icc (0:ℝ) 1)
    (hb : 0≤b) (hB : 0<B)
    (hError : b+H*Real.exp (-B)≤
      ((Real.sqrt 3-1-optimalCompetitiveRatio)*min μ 1)/(4*(Real.sqrt 3-1)))
    (hGap : normalizedScalarGap P w≤((Real.sqrt 3-1-optimalCompetitiveRatio)*min μ 1)/2) :
    ∃ (a : ℝ) (j : ℕ), b≤a ∧ j≤n ∧
      (∑ i,(P.law i).real (upperRankSegment a j i))≤B+1 ∧
      (∑ i,∫ x,(P.topRankScore H a j i x)^2 ∂P.law i)≤B+1 ∧
      optimalCompetitiveRatio*((Real.sqrt 3-1-optimalCompetitiveRatio)*min μ 1)/
        (4*(Real.sqrt 3-1)*H)≤-optimalCompetitiveRatio*P.expectedProphetResponse (P.topRankScore H a j) := by
  let R := Real.sqrt 3-1
  let g := (R-optimalCompetitiveRatio)*min μ 1
  have hR : 0<R := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hn := Real.sqrt_nonneg (3:ℝ)
    dsimp [R]
    nlinarith only [hs,hn]
  have hP := P.integrable_maximum_of_bounded hcap
  have hn := P.size_positive_of_expectedMaximum_positive (hμ.trans_le hMax)
  obtain ⟨i,_hi,hMean⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => ∫ x,x ∂P.law i) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  let K := ∫ x,x ∂P.law i
  have hK : 0≤K := integral_nonneg_of_ae (P.nonnegative i)
  have hSep := P.maximum_marginalMean_separation hP i hMax hw
  change R*(P.expectedMaximum-K)≥g-normalizedScalarGap P w at hSep
  obtain ⟨a,j,hba,hjn,_hSub,hCount,_hLow,hMiss⟩ := P.exists_topRankSet (d := b) hB
  let E : Fin n → Set ℝ := upperRankSegment a j
  have hE : ∀ k,MeasurableSet (E k) := measurableSet_upperRankSegment a j
  have hProphet := P.expectedProphet_eligibleScore_recovery hH hcap hK hb
    (fun k => hMean k (Finset.mem_univ k)) E hE
  change P.expectedMaximum-K-b-H*P.valuesLaw.real
    {x | b<Instance.maximum x ∧ ∃ k,ProphetWins x k ∧ x k∉E k}≤
    -H*P.expectedProphetResponse (P.topRankScore H a j) at hProphet
  have hMiss' := mul_le_mul_of_nonneg_left hMiss hH.le
  have hCost : b+H*P.valuesLaw.real
      {x | b<Instance.maximum x ∧ ∃ k,ProphetWins x k ∧ x k∉E k}≤g/(4*R) := by
    change b+H*Real.exp (-B)≤g/(4*R) at hError
    linarith only [hMiss',hError]
  have hBound : g/(4*R)≤-H*P.expectedProphetResponse (P.topRankScore H a j) := by
    have hCostR := (le_div_iff₀ (show 0<4*R by positivity)).mp hCost
    change normalizedScalarGap P w≤g/2 at hGap
    apply (div_le_iff₀ (show 0<4*R by positivity)).mpr
    have hPR := mul_le_mul_of_nonneg_left hProphet hR.le
    nlinarith only [hCostR,hSep,hGap,hPR]
  refine ⟨a,j,hba,hjn,hCount,(P.topRankScore_information_le H a j).trans hCount,?_⟩
  change optimalCompetitiveRatio*g/(4*R*H)≤_
  calc
    _ = (optimalCompetitiveRatio/H)*(g/(4*R)) := by field_simp
    _ ≤ (optimalCompetitiveRatio/H)*(-H*P.expectedProphetResponse (P.topRankScore H a j)) :=
      mul_le_mul_of_nonneg_left hBound (div_nonneg optimalCompetitiveRatio_nonnegative hH.le)
    _ = _ := by field_simp

end ProphetSecretary.Model
