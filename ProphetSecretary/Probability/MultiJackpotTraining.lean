import ProphetSecretary.Model.MultiJackpot
import ProphetSecretary.Probability.BoundedCouplingError
import Mathlib.Probability.HasLaw

/-! # Coupling all appended training rows

All potential samples of every appended identity receive independent Bernoulli
flags before adaptive training begins. Off the union of the flagged samples,
the complete reservoir, hence every adaptive transcript, agrees with its zero
counterpart.
-/
open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators
namespace ProphetSecretary.Probability
open ProphetSecretary.Model
variable {n : ℕ}

private lemma piDirac {ι A : Type*} [Fintype ι] [MeasurableSpace A] (x : ι → A) :
    Measure.pi (fun i => Measure.dirac (x i))=Measure.dirac x := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => Measure.dirac ())
    (f := fun i _ => x i) (fun _ => measurable_const.aemeasurable)
  simpa only [Measure.map_const,measure_univ,one_smul] using h.symm

private lemma finAddRows {n N k : ℕ} (μ : Fin n → Measure (Fin k → ℝ))
    (ν : Fin N → Measure (Fin k → ℝ)) [∀ i,IsProbabilityMeasure (μ i)]
    [∀ i,IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun z : (Fin n → Fin k → ℝ) × (Fin N → Fin k → ℝ) =>
      (Fin.addCases z.1 z.2 : Fin (n+N) → Fin k → ℝ))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi (Fin.addCases μ ν)) := by
  let ρ : Fin (n+N) → Measure (Fin k → ℝ) := Fin.addCases μ ν
  haveI : ∀ i,IsProbabilityMeasure (ρ i) := by
    intro i
    induction i using Fin.addCases with
    | left j => simpa [ρ] using (inferInstance : IsProbabilityMeasure (μ j))
    | right j => simpa [ρ] using (inferInstance : IsProbabilityMeasure (ν j))
  let σ : Fin n ⊕ Fin N → Measure (Fin k → ℝ) := Sum.elim μ ν
  haveI : ∀ i,IsProbabilityMeasure (σ i) := by intro i; cases i <;> dsimp [σ] <;> infer_instance
  have hs := measurePreserving_sumPiEquivProdPi_symm σ
  have hf := measurePreserving_piCongrLeft (α := fun _ : Fin (n+N) => Fin k → ℝ) ρ finSumFinEquiv
  have he : (fun i : Fin n ⊕ Fin N => ρ (finSumFinEquiv i))=σ := by
    funext i
    cases i <;> simp [ρ,σ]
  rw [he] at hf
  convert hf.comp hs using 1
  · funext z i
    induction i using Fin.addCases with
    | left j => simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]; rfl
    | right j => simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]; rfl
  · rfl

noncomputable def appendedTrainingCoins (N k : ℕ) (p : unitInterval) : Measure (Fin N → Fin k → Bool) :=
  Measure.pi (fun _ => jackpotCoins k p)
instance (N k : ℕ) (p : unitInterval) : IsProbabilityMeasure (appendedTrainingCoins N k p) := by
  unfold appendedTrainingCoins
  infer_instance

def appendTrainingReservoir {n N k : ℕ} (A : ℝ)
    (b : Fin N → Fin k → Bool) (y : Reservoir n k) : Reservoir (n+N) k :=
  Fin.addCases y (fun j l => if b j l=true then A else 0)

lemma appendTrainingReservoir_measurePreserving (P : Instance n) (N k : ℕ)
    (p : unitInterval) (A : ℝ) (hA : 0≤A) :
    MeasurePreserving (fun z : Reservoir n k × (Fin N → Fin k → Bool) =>
      appendTrainingReservoir A z.2 z.1)
      ((P.reservoirLaw k).prod (appendedTrainingCoins N k p))
      ((P.appendJackpots N p A hA).reservoirLaw k) := by
  have hb : MeasurePreserving (fun b : Fin N → Fin k → Bool =>
      fun j l => if b j l=true then A else (0:ℝ))
      (appendedTrainingCoins N k p)
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin k => bernoulliMeasure A 0 p))) := by
    exact measurePreserving_pi _ _ (fun _ => MultiJackpot.bitRewards_measurePreserving k p A)
  have h := (finAddRows (fun i => Measure.pi (fun _ : Fin k => P.law i))
      (fun _ : Fin N => Measure.pi (fun _ : Fin k => bernoulliMeasure A 0 p))).comp
    ((MeasurePreserving.id (P.reservoirLaw k)).prod hb)
  convert h using 1
  · rfl
  · change Measure.pi (fun i => Measure.pi (fun _ : Fin k => (P.appendJackpots N p A hA).law i))=_
    congr 1
    funext i
    induction i using Fin.addCases with
    | left j => simp only [Instance.appendJackpots,Fin.addCases_left]
    | right j => simp only [Instance.appendJackpots,Fin.addCases_right]

lemma appendZeroTrainingReservoir_measurePreserving (P : Instance n) (N k : ℕ) :
    MeasurePreserving (appendTrainingReservoir (N:=N) 0 (fun _ _ => false))
      (P.reservoirLaw k) ((P.appendZeros N).reservoirLaw k) := by
  have h := appendTrainingReservoir_measurePreserving P N k (0:unitInterval) 0 (le_refl 0)
  have hCoins : appendedTrainingCoins N k (0:unitInterval)=Measure.dirac (fun _ _ => false) := by
    simp only [appendedTrainingCoins,jackpotCoins,bernoulliMeasure_zero]
    rw [piDirac,piDirac]
  rw [hCoins] at h
  have hz : P.appendJackpots N (0:unitInterval) 0 (le_refl 0)=P.appendZeros N := by
    cases P
    simp [Instance.appendJackpots,Instance.appendZeros]
  rw [hz] at h
  have hm : MeasurePreserving (fun y : Reservoir n k => (y,fun _ : Fin N => fun _ : Fin k => false))
      (P.reservoirLaw k) ((P.reservoirLaw k).prod (Measure.dirac (fun _ : Fin N => fun _ : Fin k => false))) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.prod_dirac]
  exact h.comp hm

lemma appendedTrainingCoins_bad_probability (N k : ℕ) (p : unitInterval) :
    (appendedTrainingCoins N k p).real {b | ∃ j l,b j l=true}≤(N:ℝ)*k*p := by
  have hEq : {b : Fin N → Fin k → Bool | ∃ j l,b j l=true}=
      ⋃ j : Fin N,{b | badJackpotCoins (b j)} := by ext b; simp [badJackpotCoins]
  rw [hEq]
  calc
    _≤∑ j : Fin N,(appendedTrainingCoins N k p).real {b | badJackpotCoins (b j)} :=
      measureReal_iUnion_fintype_le _
    _≤∑ _ : Fin N,(k:ℝ)*p := by
      apply Finset.sum_le_sum
      intro j _
      have he := measurePreserving_eval (fun _ : Fin N => jackpotCoins k p) j
      have heq : (appendedTrainingCoins N k p).real {b | badJackpotCoins (b j)}=
          (jackpotCoins k p).real {b | badJackpotCoins b} := by
        rw [← he.map_eq,map_measureReal_apply he.measurable (measurableSet_badJackpotCoins k)]
        rfl
      rw [heq]
      exact badJackpotCoins_probability_le k p
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- A bounded statistic of the complete adaptive training output changes by
at most the probability of a flag in one of the `N k` potential samples. -/
theorem appendedTraining_integral_difference_le {N k : ℕ} {Seed : Type*}
    [MeasurableSpace Seed] (P : Instance n) (ν : Measure Seed) [IsProbabilityMeasure ν]
    (p : unitInterval) (A : ℝ) (hA : 0≤A)
    (F : Reservoir (n+N) k × Seed → ℝ) (hF : Measurable F) {D : ℝ}
    (hD : 0≤D) (hBound : ∀ d,|F d|≤D) :
    |(∫ d,F d ∂((P.appendJackpots N p A hA).reservoirLaw k).prod ν)-
      (∫ d,F d ∂((P.appendZeros N).reservoirLaw k).prod ν)|≤2*D*((N:ℝ)*k*p) := by
  let C := ((P.reservoirLaw k).prod (appendedTrainingCoins N k p)).prod ν
  let a : (Reservoir n k × (Fin N → Fin k → Bool)) × Seed → Reservoir (n+N) k × Seed :=
    fun z => (appendTrainingReservoir A z.1.2 z.1.1,z.2)
  let b : (Reservoir n k × (Fin N → Fin k → Bool)) × Seed → Reservoir (n+N) k × Seed :=
    fun z => (appendTrainingReservoir 0 (fun _ _ => false) z.1.1,z.2)
  let E : Set ((Reservoir n k × (Fin N → Fin k → Bool)) × Seed) :=
    {z | ∃ j l,z.1.2 j l=true}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun l =>
      measurableSet_eq_fun (by fun_prop) measurable_const
  have ha : MeasurePreserving a C (((P.appendJackpots N p A hA).reservoirLaw k).prod ν) :=
    (appendTrainingReservoir_measurePreserving P N k p A hA).prod (MeasurePreserving.id ν)
  have hb0 : MeasurePreserving (fun z : Reservoir n k × (Fin N → Fin k → Bool) =>
      appendTrainingReservoir (N:=N) 0 (fun _ _ => false) z.1)
      ((P.reservoirLaw k).prod (appendedTrainingCoins N k p)) ((P.appendZeros N).reservoirLaw k) :=
    (appendZeroTrainingReservoir_measurePreserving P N k).comp measurePreserving_fst
  have hb : MeasurePreserving b C (((P.appendZeros N).reservoirLaw k).prod ν) :=
    hb0.prod (MeasurePreserving.id ν)
  have hAgree (z) (hz : z∉E) : a z=b z := by
    change (appendTrainingReservoir A z.1.2 z.1.1,z.2)=
      (appendTrainingReservoir 0 (fun _ _ => false) z.1.1,z.2)
    congr 1
    funext i l
    induction i using Fin.addCases with
    | left j => simp only [appendTrainingReservoir,Fin.addCases_left]
    | right j =>
      have hn : z.1.2 j l≠true := fun hj => hz ⟨j,l,hj⟩
      simp only [appendTrainingReservoir,Fin.addCases_right,if_neg hn,Bool.false_eq_true,ite_false]
  have h := integral_sub_abs_le_of_eq_off C (F ∘ a) (F ∘ b)
    (hF.comp ha.measurable) (hF.comp hb.measurable) hD (fun z => hBound _) (fun z => hBound _) E hE
    (fun z hz => congrArg F (hAgree z hz))
  rw [ha.hasLaw.integral_comp hF.aestronglyMeasurable,
    hb.hasLaw.integral_comp hF.aestronglyMeasurable] at h
  have hCoin : C.real E≤(N:ℝ)*k*p := by
    have hp : MeasurePreserving (fun z : (Reservoir n k × (Fin N → Fin k → Bool)) × Seed => z.1.2)
        C (appendedTrainingCoins N k p) := measurePreserving_snd.comp measurePreserving_fst
    have he : C.real E=(appendedTrainingCoins N k p).real {c | ∃ j l,c j l=true} := by
      rw [← hp.map_eq,map_measureReal_apply hp.measurable]
      · rfl
      · simp only [Set.setOf_exists]
        exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun l =>
          measurableSet_eq_fun (by fun_prop) measurable_const
    rw [he]
    exact appendedTrainingCoins_bad_probability N k p
  exact h.trans (mul_le_mul_of_nonneg_left hCoin (by positivity))

end ProphetSecretary.Probability
