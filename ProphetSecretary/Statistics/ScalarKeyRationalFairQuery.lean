import ProphetSecretary.Statistics.IndependentKeyRationalDecode
import ProphetSecretary.Statistics.ScalarKeyQueryValueMap
import ProphetSecretary.Statistics.ScalarKeyFairQuery
import ProphetSecretary.Analysis.SixSampleCountedMap
import ProphetSecretary.Statistics.ScalarPlannerRationalQuery

/-! # The exact rational independent-key query driven by fair bits -/

open MeasureTheory
open scoped BigOperators

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ}

lemma countedScalarKeyQueryAtLevel_ratCast (rows : Vector (List ℚ) n) (x : ScalarPlannerListState n ℚ)
    (r : ℕ) (p : ℚ) (Hq : ∃ j : ℕ,(1/4:ℚ)^j≤p) (Hr : ∃ j : ℕ,(1/4:ℝ)^j≤(p:ℝ))
    (s : Fin (confidenceCopyCount p Hq) → SixSampleTree ((Fin n → ℚ) × (Fin n → ℚ)) r) :
    (countedScalarKeyQueryAtLevel (plannerRowsRatCast rows) (scalarPlannerStateRatCast x) r (p:ℝ) Hr
      (fun i => sixSampleTreeMap (keyMapSeed (fun q : ℚ => (q:ℝ))) r
        (s (Fin.cast (confidenceCopyCount_ratCast p Hq Hr) i)))).value=
      ((countedScalarKeyQueryAtLevel rows x r p Hq s).value:ℝ) := by
  exact countedScalarKeyQueryAtLevel_valueMap (Rat.castHom ℝ)
    (by intro a b h; exact Rat.cast_lt.mpr h) rows x r p Hq Hr s

def countedRationalKeyFairQueryAtLevel (rows : Vector (List ℚ) n) (x : ScalarPlannerListState n ℚ)
    (r : ℕ) (p : ℚ) (H : ∃ j : ℕ,(1/4:ℚ)^j≤p) (b : ℕ)
    (bits : Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeyFairSeed n b) r) : MedianCopiesResult ℚ :=
  let decoded := Vector.ofFn (fun j : Fin (confidenceCopyCount p H) =>
    countedSixSampleTreeMap (countedStoredIndependentKeyFairSeed b) r (bits j))
  let q := countedScalarKeyQueryAtLevel rows x r p H (fun j => (decoded.get j).1)
  {q with work := q.work+(∑ j : Fin (confidenceCopyCount p H),(decoded.get j).2)+3}

private lemma keyCopyGet {A : Type*} {c : ℕ} (f : Fin c → A) (i : Fin c) : (Vector.ofFn f).get i=f i := by simp [Vector.get]

lemma countedRationalKeyFairQueryAtLevel_work (rows : Vector (List ℚ) n) (m : ℕ)
    (hRows : ∀ i,(rows.get i).length≤m) (x : ScalarPlannerListState n ℚ) (hx : scalarKeyValid x)
    (r : ℕ) (p : ℚ) (H : ∃ j : ℕ,(1/4:ℚ)^j≤p) (b : ℕ)
    (bits : Fin (confidenceCopyCount p H) → SixSampleTree (IndependentKeyFairSeed n b) r) :
    let C := confidenceCopyCount p H
    (countedRationalKeyFairQueryAtLevel rows x r p H b bits).work≤
      20*(n+1)*(m+1)+40*(n+1)+C*(100*(scalarKeyPrimitiveBound n m+1)*13^r+3)+10*(C+1)^2+8+
        C*(40*(n+1)*(b+1)+40)*13^r := by
  dsimp only
  let ts := fun j => (countedSixSampleTreeMap (countedStoredIndependentKeyFairSeed b) r (bits j)).1
  have hq := countedScalarKeyQueryAtLevel_work rows m hRows x hx r p H ts
  have hD (j : Fin (confidenceCopyCount p H)) :
      (countedSixSampleTreeMap (countedStoredIndependentKeyFairSeed b) r (bits j)).2≤
        (40*(n+1)*(b+1)+40)*13^r :=
    (countedSixSampleTreeMap_work _ _ (countedStoredIndependentKeyFairSeed_work b) r (bits j)).trans
      (Nat.mul_le_mul_left _ (sixSampleTreeWork_le r (bits j)))
  have hSum := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hD j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hSum
  simp only [countedRationalKeyFairQueryAtLevel,keyCopyGet]
  change (countedScalarKeyQueryAtLevel rows x r p H ts).work+
    (∑ j : Fin (confidenceCopyCount p H),(countedSixSampleTreeMap (countedStoredIndependentKeyFairSeed b) r (bits j)).2)+3≤_
  simp only [Nat.mul_assoc] at hq hSum ⊢
  omega

lemma countedRationalKeyFairQueryAtLevel_value (y : (i : Fin n) → Fin (k i) → ℚ)
    (x : ScalarPlannerListState n ℚ) (hx : scalarKeyValid x) (r : ℕ) (p : ℚ)
    (Hq : ∃ j : ℕ,(1/4:ℚ)^j≤p) (Hr : ∃ j : ℕ,(1/4:ℝ)^j≤(p:ℝ)) (b : ℕ)
    (bits : Fin (confidenceCopyCount p Hq) → SixSampleTree (IndependentKeyFairSeed n b) r) :
    ((countedRationalKeyFairQueryAtLevel (plannerStoredRows y) x r p Hq b bits).value:ℝ)=
      (scalarKeyFairQuery (fun i j => (y i j:ℝ)) b
        (scalarPlannerListInterpret (scalarPlannerStateRatCast x)) r (p:ℝ) Hr
        (fun j => bits (Fin.cast (confidenceCopyCount_ratCast p Hq Hr) j))).value := by
  let ts := fun j => sixSampleTreeMap (fun s => (countedStoredIndependentKeyFairSeed b s).1) r (bits j)
  have ht : (fun j => (countedSixSampleTreeMap (countedStoredIndependentKeyFairSeed b) r (bits j)).1)=ts := by
    funext j; exact countedSixSampleTreeMap_value _ _ _
  simp only [countedRationalKeyFairQueryAtLevel,keyCopyGet]
  rw [ht]
  rw [←countedScalarKeyQueryAtLevel_ratCast _ x r p Hq Hr ts,plannerRowsRatCast_ofFn]
  rw [countedScalarKeyQueryAtLevel_value _ _ hx]
  unfold scalarKeyFairQuery
  apply congrArg (fun q : MedianCopiesResult ℝ => q.value)
  apply congrArg (scalarKeyQueryAtLevel (fun i j => (y i j:ℝ))
    (scalarPlannerListInterpret (scalarPlannerStateRatCast x)) r (p:ℝ) Hr)
  funext j
  simp only [ts,sixSampleTreeMap_comp,Function.comp_def,countedStoredIndependentKeyFairSeed_ratCast]

variable [∀ i, NeZero (k i)]

/-- The actual rational query has the scalar planner's error guarantee
under the fair-bit tree law. The bound is over the complete random
reservoir, with the empirical rows and current state fixed. -/
theorem countedRationalKeyFairQueryAtLevel_correct (y : (i : Fin n) → Fin (k i) → ℚ)
    (hy : ∀ i j, 0 ≤ (y i j : ℝ)) (hcap : ∀ i j, (y i j : ℝ) ≤ 1)
    (x : ScalarPlannerListState n ℚ) (hx : scalarKeyValid x) (r : ℕ) (h : ℝ) (p : ℚ)
    (hh : 0 < h) (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (Hq : ∃ j : ℕ, (1/4 : ℚ)^j ≤ p) (b : ℕ)
    (hprec : (scalarPlannerWeight (fun i j => (y i j : ℝ)) x.1.toFinset)^2 *
      (1/3 : ℝ)^r/16 ≤ (h/2)^2/64)
    (hgrid : scalarPlannerWeight (fun i j => (y i j : ℝ)) x.1.toFinset *
      (4+((n:ℝ)+1)^2)/h≤((2^b:ℕ):ℝ)) :
    let C := confidenceCopyCount p Hq
    let μ := Measure.pi (fun _ : Fin C => sixSampleTreeLaw (independentKeyFairSeedLaw n b) r)
    let Q := countedRationalKeyFairQueryAtLevel (plannerStoredRows y) x r p Hq b
    let v := scalarPlannerValue (fun i j => (y i j : ℝ)) hy
      (scalarPlannerListInterpret (scalarPlannerStateRatCast x))
    Measurable (fun bits => ((Q bits).value : ℝ)) ∧
      μ.real {bits | h < |((Q bits).value : ℝ) - v|} ≤ (p : ℝ) := by
  dsimp only
  let Hr := (exists_quarter_pow_le_ratCast p).mpr Hq
  let μ := sixSampleTreeLaw (independentKeyFairSeedLaw n b) r
  let C := confidenceCopyCount p Hq
  let C' := confidenceCopyCount (p : ℝ) Hr
  let mapBits : (Fin C → SixSampleTree (IndependentKeyFairSeed n b) r) →
      (Fin C' → SixSampleTree (IndependentKeyFairSeed n b) r) :=
    fun a j => a (Fin.cast (confidenceCopyCount_ratCast p Hq Hr) j)
  have hm : MeasurePreserving mapBits (Measure.pi (fun _ : Fin C => μ))
      (Measure.pi (fun _ : Fin C' => μ)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin C => μ)
      (finCongr (confidenceCopyCount_ratCast p Hq Hr))).symm
  have hc := scalarKeyFairQuery_correct (fun i j => (y i j : ℝ)) hy hcap b
    (scalarPlannerListInterpret (scalarPlannerStateRatCast x)) r h (p : ℝ) hh hp hp1 Hr hprec hgrid
  let Q := scalarKeyFairQuery (fun i j => (y i j : ℝ)) b
    (scalarPlannerListInterpret (scalarPlannerStateRatCast x)) r (p : ℝ) Hr
  let v := scalarPlannerValue (fun i j => (y i j : ℝ)) hy
    (scalarPlannerListInterpret (scalarPlannerStateRatCast x))
  have he (bits : Fin C → SixSampleTree (IndependentKeyFairSeed n b) r) :
      ((countedRationalKeyFairQueryAtLevel (plannerStoredRows y) x r p Hq b bits).value : ℝ) =
        (Q (mapBits bits)).value := countedRationalKeyFairQueryAtLevel_value y x hx r p Hq Hr b bits
  simp_rw [he]
  refine ⟨hc.1.comp hm.measurable, ?_⟩
  have hSet : MeasurableSet {bits | h < |(Q bits).value-v|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hc.1.sub measurable_const))
  change (Measure.pi (fun _ : Fin C => μ)).real (mapBits ⁻¹' {bits | h < |(Q bits).value-v|}) ≤ _
  rw [Measure.real, ← Measure.map_apply hm.measurable hSet, hm.map_eq]
  exact hc.2.1

end ProphetSecretary.Statistics
