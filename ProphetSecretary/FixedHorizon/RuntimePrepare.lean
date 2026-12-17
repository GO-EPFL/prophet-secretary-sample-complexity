import ProphetSecretary.FixedHorizon.RuntimeDecision
import ProphetSecretary.FixedHorizon.RuntimeLearner

/-! # The two-block preparation program

The first block supplies the empirical distribution. The computed
target is shifted before decoding the validation rank. Each grid point
on a profile uses the same clocks, mixture, branch and query array.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace ProphetSecretary.FixedHorizon.Runtime
open ProphetSecretary.Model ProphetSecretary.Statistics.Calibration

noncomputable section

variable {n m J : ℕ} {S : Type}
open ProphetSecretary.Statistics ProphetSecretary.Probability
variable {T : Type}

abbrev TargetQuery (n m : ℕ) (T : Type) := Reservoir n m → ℝ → T → ℝ × ℕ
abbrev Profile (n J : ℕ) (S : Type) := World n (RunSeed n J S) × ℝ

def category (lo d s width mix : ℝ) (query : Query n m S)
    (a : Reservoir n m) (ω : Profile n J S) : Fin (J+2) × ℕ :=
  let table := Vector.ofFn fun j : Fin (J+1) => validationTime lo d s width mix query a j ω.1
  let c := countedDiscreteCategory (fun j => (table.get j).1) ω.2
  (c.1,c.2 + ∑ j : Fin (J+1), ((table.get j).2+3))

def categoryWork (n m J W : ℕ) := 7*(J+1)+3 + (J+1)*(validationTimeWork n m J W+3)

private lemma table_get {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) :
    (Vector.ofFn f).get i=f i := Vector.getElem_ofFn i.isLt

lemma category_work (lo d s width mix : ℝ) (query : Query n m S)
    (a : Reservoir n m) (ω : Profile n J S) {W : ℕ} (hw : ∀ A u z e, (query a A u z e).2 ≤ W) :
    (category lo d s width mix query a ω).2 ≤ categoryWork n m J W := by
  simp only [category,table_get,categoryWork]
  refine Nat.add_le_add (countedDiscreteCategory_work _ _) ?_
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    Nat.add_le_add_right (validationTime_work lo d s width mix query a j ω.1 hw) 3)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using h

lemma category_value (lo d s width mix : ℝ) (query : Query n m S)
    (q : Reservoir n m) (ω : Profile n J S) :
    (category lo d s width mix query (calibratedReservoir q) ω).1 =
      orderedDurationIndex (Validation.times (family lo d s width mix (values query)) q ω.1) ω.2 := by
  simp only [category,table_get,validationTime_value,countedDiscreteCategory_value]

def fit (lo d s width mix shift : ℝ) (tq : TargetQuery n m T) (query : Query n m S)
    (q : Reservoir n m) (r : Fin (J+1) → T) (v : Fin m → Profile n J S) :
    CountedDiscretePreparation ℝ n m J :=
  let cutoff := countedRealCountCutoff m
  let p := countedPlannerProbabilities (plannerStoredRows q)
  let a := discreteStoredInput cutoff.1 q
  let M := countedEmpiricalMaximum (empiricalStoredRows a)
  let rho := countedDiscreteTarget M.1 (fun j : Fin (J+1) => familyCoefficient lo (1/4) J j.val)
    m (tq a) r
  let c := Vector.ofFn (fun l : Fin m => category lo d s width mix query a (v l))
  let idx := countedDiscreteSelection (fun l => (c.get l).1) (rho.1-shift)
  ⟨a,idx.1,cutoff.2+p.2+M.2+rho.2+(∑ l : Fin m, ((c.get l).2+5))+idx.2+
    12*(n+1)*(m+1)+12*(J+1)+20⟩

def fitWork (n m J WT WP : ℕ) :=
  12*m+9+20*(n+1)*(m+1)+100*(n+1)^2*(m+1)^2+((J+1)*(WT+11)+3)+
    m*(categoryWork n m J WP+5)+(8*(m+1)^2+4*m+7)+12*(n+1)*(m+1)+12*(J+1)+20

variable [NeZero m]

lemma fit_rows (lo d s width mix shift : ℝ) (tq : TargetQuery n m T) (query : Query n m S)
    (q : Reservoir n m) (r : Fin (J+1) → T) (v : Fin m → Profile n J S) :
    (fit lo d s width mix shift tq query q r v).rows = calibratedReservoir q := by
  simp only [fit,countedRealCountCutoff_value,discreteStoredInput_value]

lemma fit_selected (lo d s width mix : ℝ) {shift : ℝ} (hshift : shift ∈ Ico (0:ℝ) (1/2))
    (tq : TargetQuery n m T) (query : Query n m S) (q : Reservoir n m)
    (r : Fin (J+1) → T) (v : Fin m → Profile n J S) :
    (fit lo d s width mix shift tq query q r v).selected =
      discreteSelectedPolicyIndex
        (Validation.categories (family lo d s width mix (values query)) q v)
        (target lo shift (fun a z e => (tq a z e).1) (q,r)) := by
  let a := calibratedReservoir q
  have hM : (countedEmpiricalMaximum (empiricalStoredRows a)).1=(totalEmpiricalInstance a).expectedMaximum :=
    countedEmpiricalMaximum_eq_legacy (reservoirCoordinates a)
  have ht := target_range lo hshift (fun a z e => (tq a z e).1) (q,r)
  simp only [fit,countedRealCountCutoff_value,discreteStoredInput_value,table_get,category_value,
    countedDiscreteTarget_value]
  rw [hM]
  exact countedDiscreteSelection_value _ _ ⟨ht.1,ht.2.trans (by norm_num)⟩

lemma fit_work (lo d s width mix shift : ℝ) (tq : TargetQuery n m T) (query : Query n m S)
    (q : Reservoir n m) (r : Fin (J+1) → T) (v : Fin m → Profile n J S) {WT WP : ℕ}
    (ht : ∀ z e, (tq (calibratedReservoir q) z e).2 ≤ WT)
    (hp : ∀ A u z e, (query (calibratedReservoir q) A u z e).2 ≤ WP) :
    (fit lo d s width mix shift tq query q r v).work ≤ fitWork n m J WT WP := by
  let a := calibratedReservoir q
  have hsum := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
    Nat.add_le_add_right (category_work lo d s width mix query a (v l) hp) 5)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  have hprob := countedPlannerProbabilities_work (plannerStoredRows q) m (fun _ => by simp)
  have hmax := countedEmpiricalMaximum_work_le_rows a (fun _ => le_rfl)
  simp only [fit,countedRealCountCutoff_value,discreteStoredInput_value,table_get,fitWork]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (countedRealCountCutoff_work m) hprob) hmax)
      (countedDiscreteTarget_work _ _ m _ r WT ht)) hsum)
        (countedDiscreteSelection_work _ _)) _) _) _

end

end ProphetSecretary.FixedHorizon.Runtime
