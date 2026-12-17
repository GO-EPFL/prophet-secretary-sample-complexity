import ProphetSecretary.Probability.UniformRanks
import Mathlib.Logic.Equiv.Fintype

/-! # Two specified identities in an initial uniform-rank segment -/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Probability
open ProphetSecretary.Model
variable {N : ℕ}

noncomputable def rankPairIndicator (r : ℕ) (i j : Fin N) (u : Fin N → ℝ) : ℝ :=
  if i≠j ∧ clockRank u i<r ∧ clockRank u j<r then 1 else 0

lemma measurable_rankPairIndicator (r : ℕ) (i j : Fin N) : Measurable (rankPairIndicator r i j) := by
  by_cases hij : i=j
  · subst j
    have he : rankPairIndicator r i i=(fun _ => (0:ℝ)) := by funext u; simp [rankPairIndicator]
    rw [he]
    exact measurable_const
  · have he : rankPairIndicator r i j=(fun u => if clockRank u i<r ∧ clockRank u j<r then (1:ℝ) else 0) := by
      funext u
      simp [rankPairIndicator,hij]
    rw [he]
    exact Measurable.ite ((measurableSet_lt (measurable_clockRank i) measurable_const).inter
      (measurableSet_lt (measurable_clockRank j) measurable_const)) measurable_const measurable_const

lemma sum_rankPairIndicator {r : ℕ} (hr : r≤N) (u : Fin N → ℝ) (hu : Function.Injective u) :
    (∑ i : Fin N,∑ j : Fin N,rankPairIndicator r i j u)=(r:ℝ)*((r:ℝ)-1) := by
  let a : Fin N → ℝ := fun i => if clockRank u i<r then 1 else 0
  have he (i j : Fin N) : rankPairIndicator r i j u=a i*a j-(if i=j then a i else 0) := by
    by_cases hij : i=j
    · subst j; simp [rankPairIndicator,a]; split_ifs <;> norm_num
    · dsimp [rankPairIndicator,a]; split_ifs <;> simp_all
  have hA : (∑ i,a i)=(r:ℝ) := sum_clockRank_cutoff hr u hu
  simp_rw [he]
  simp only [Finset.sum_sub_distrib]
  have hProd : (∑ i : Fin N,∑ j : Fin N,a i*a j)=(∑ i,a i)*(∑ j,a j) := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  have hDiag : (∑ i : Fin N,∑ j : Fin N,if i=j then a i else 0)=∑ i,a i := by simp
  rw [hProd,hDiag,hA]
  ring

lemma exists_perm_maps_pair {a b i j : Fin N} (hab : a≠b) (hij : i≠j) :
    ∃ p : Equiv.Perm (Fin N),p a=i ∧ p b=j := by
  let f : Bool → Fin N := fun x => if x then a else b
  let g : Bool → Fin N := fun x => if x then i else j
  have hf : Function.Injective f := by intro x y h; cases x <;> cases y <;> simp_all [f]
  have hg : Function.Injective g := by intro x y h; cases x <;> cases y <;> simp_all [g]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨p,by simpa [f,g] using hp true,
    by simpa [f,g] using hp false⟩

/-- A specified ordered pair of distinct identities lies in the first
`r` arrivals with probability `r(r-1)/(N(N-1))`. -/
theorem integral_rankPairIndicator (a b : Fin N) (hab : a≠b) {r : ℕ} (hr : r≤N) :
    (∫ u,rankPairIndicator r a b u ∂Instance.clocksLaw N)=
      (r:ℝ)*((r:ℝ)-1)/((N:ℝ)*((N:ℝ)-1)) := by
  have hf (i j : Fin N) : Measurable (rankPairIndicator r i j) := measurable_rankPairIndicator r i j
  have hi (i j : Fin N) : Integrable (rankPairIndicator r i j) (Instance.clocksLaw N) :=
    Integrable.of_bound (hf i j).aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun u => by unfold rankPairIndicator; split_ifs <;> norm_num))
  let c := ∫ u,rankPairIndicator r a b u ∂Instance.clocksLaw N
  have hSame (i j : Fin N) (hij : i≠j) : (∫ u,rankPairIndicator r i j u ∂Instance.clocksLaw N)=c := by
    obtain ⟨p,hpa,hpb⟩ := exists_perm_maps_pair hab hij
    have hp := Instance.clock_reindex_measurePreserving p
    have h := integral_map (μ:=Instance.clocksLaw N) hp.measurable.aemeasurable (hf a b).aestronglyMeasurable
    rw [hp.map_eq] at h
    have he (u : Fin N → ℝ) : rankPairIndicator r a b (fun j => u (p j))=rankPairIndicator r i j u := by
      simp [rankPairIndicator,clockRank_reindex,hpa,hpb,hab,hij]
    simp_rw [he] at h
    exact h.symm
  have hInt (i j : Fin N) : (∫ u,rankPairIndicator r i j u ∂Instance.clocksLaw N)=c-(if i=j then c else 0) := by
    by_cases hij : i=j
    · subst j; simp [rankPairIndicator]
    · rw [hSame i j hij,if_neg hij,sub_zero]
  have hSum : (∑ i : Fin N,∑ j : Fin N,∫ u,rankPairIndicator r i j u ∂Instance.clocksLaw N)=
      (r:ℝ)*((r:ℝ)-1) := by
    have he (i : Fin N) : (∑ j : Fin N,∫ u,rankPairIndicator r i j u ∂Instance.clocksLaw N)=
        ∫ u,∑ j : Fin N,rankPairIndicator r i j u ∂Instance.clocksLaw N := (integral_finsetSum _ (fun j _ => hi i j)).symm
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    calc
      _ = ∫ _u : Fin N → ℝ,(r:ℝ)*((r:ℝ)-1) ∂Instance.clocksLaw N := integral_congr_ae (by
        filter_upwards [Instance.clocks_pairwise_distinct (n:=N)] with u hu
        exact sum_rankPairIndicator hr u hu)
      _ = _ := by simp
  simp_rw [hInt] at hSum
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hDiag : (∑ i : Fin N,∑ j : Fin N,if i=j then c else 0)=(N:ℝ)*c := by simp
  rw [hDiag] at hSum
  have hN : 2≤N := by
    by_contra h
    have h1 : N≤1 := by omega
    apply hab
    apply Fin.ext
    have ha := a.is_lt
    have hb := b.is_lt
    omega
  have hNz : (N:ℝ)*((N:ℝ)-1)≠0 := by
    have hN' : (2:ℝ)≤N := by exact_mod_cast hN
    exact (mul_pos (by linarith : (0:ℝ)<N) (by linarith : (0:ℝ)<(N:ℝ)-1)).ne'
  apply (eq_div_iff hNz).mpr
  change c*((N:ℝ)*((N:ℝ)-1))=_
  nlinarith only [hSum]

end ProphetSecretary.Probability
