import ProphetSecretary.Statistics.DiscreteValidation
import ProphetSecretary.Statistics.DiscreteNumericalTarget
import ProphetSecretary.Statistics.Implementation.CalibrationExecutionData

/-! # Executing the discrete target and validation quantile -/

open scoped BigOperators

namespace ProphetSecretary.Statistics.Calibration
open ProphetSecretary.Probability

variable {J m : ℕ} {K TSeed : Type}

def countedDiscreteMinimum {V : Type*} [LinearOrder V] (a : V) : List (V × ℕ) → V × ℕ
  | [] => (a,1)
  | b::l =>
    let q := countedDiscreteMinimum (min a b.1) l
    (q.1,b.2+q.2+3)

lemma countedDiscreteMinimum_value {V : Type*} [LinearOrder V] (a : V) (l : List (V × ℕ)) :
    (countedDiscreteMinimum a l).1=(l.map Prod.fst).foldl min a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simpa only [countedDiscreteMinimum,List.map_cons,List.foldl_cons] using ih (min a b.1)

lemma countedDiscreteMinimum_work {V : Type*} [LinearOrder V] (a : V) (l : List (V × ℕ))
    (W : ℕ) (hW : ∀ b∈l,b.2≤W) :
    (countedDiscreteMinimum a l).2≤1+l.length*(W+3) := by
  induction l generalizing a with
  | nil => simp [countedDiscreteMinimum]
  | cons b l ih =>
    have hb := hW b List.mem_cons_self
    have ht := ih (min a b.1) (fun c hc => hW c (List.mem_cons_of_mem _ hc))
    simp only [countedDiscreteMinimum,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private lemma le_discrete_min_fold {V : Type*} [LinearOrder V] (l : List V) (a b : V) :
    b≤l.foldl min a ↔ b≤a ∧ ∀ x∈l,b≤x := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,ih,le_min_iff,List.mem_cons]
    aesop

private lemma fold_min_ofFn {V : Type*} [LinearOrder V] (a : V) (v : Fin (J+1) → V) :
    (List.ofFn v).foldl min a=min a (Finset.univ.inf' ⟨0,Finset.mem_univ _⟩ v) := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_discrete_min_fold,le_min_iff]
  simp only [Finset.le_inf'_iff,Finset.mem_univ,true_implies]
  constructor
  · intro h
    exact ⟨h.1,fun j => h.2 (v j) (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact h.2 j

def countedDiscreteTarget [Field K] [LinearOrder K] (M : K) (z : Fin (J+1) → K) (m : ℕ)
    (estimate : K → TSeed → K × ℕ) (r : Fin (J+1) → TSeed) : K × ℕ :=
  let vals := List.ofFn fun j : Fin (J+1) =>
    let q := estimate (z j) (r j)
    ((q.1+1/(m:K))/(M+z j),q.2+8)
  let q := countedDiscreteMinimum (3/4:K) vals
  (max (1/2) q.1,q.2+2)

lemma countedDiscreteTarget_work [Field K] [LinearOrder K] (M : K) (z : Fin (J+1) → K) (m : ℕ)
    (estimate : K → TSeed → K × ℕ) (r : Fin (J+1) → TSeed) (W : ℕ)
    (hW : ∀ z s,(estimate z s).2≤W) :
    (countedDiscreteTarget M z m estimate r).2≤(J+1)*(W+11)+3 := by
  have h := countedDiscreteMinimum_work (3/4:K)
    (List.ofFn (fun j : Fin (J+1) =>
      (((estimate (z j) (r j)).1+1/(m:K))/(M+z j),(estimate (z j) (r j)).2+8))) (W+8)
    (by intro q hq; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq; exact Nat.add_le_add_right (hW _ _) 8)
  simp only [List.length_ofFn] at h
  exact (Nat.add_le_add_right h 2).trans_eq (by ring)

lemma countedDiscreteTarget_value (M : ℝ) (z : Fin (J+1) → ℝ) (m : ℕ)
    (estimate : ℝ → TSeed → ℝ × ℕ) (r : Fin (J+1) → TSeed) :
    (countedDiscreteTarget M z m estimate r).1=
      discreteNumericalTarget M z m (fun j => (estimate (z j) (r j)).1) := by
  simp only [countedDiscreteTarget,countedDiscreteMinimum_value,List.map_ofFn,Function.comp_def,
    fold_min_ofFn,discreteNumericalTarget,clipCalibrationTarget]

def countedDiscreteCategory [LE K] [DecidableLE K] (t : Fin (J+1) → K) (u : K) : Fin (J+2) × ℕ :=
  let vals := List.ofFn (fun j : Fin (J+1) => (if u≤t j then j.castSucc else Fin.last (J+1),4))
  let q := countedDiscreteMinimum (Fin.last (J+1)) vals
  (q.1,q.2+2)

lemma countedDiscreteCategory_work [LE K] [DecidableLE K] (t : Fin (J+1) → K) (u : K) :
    (countedDiscreteCategory t u).2≤7*(J+1)+3 := by
  have h := countedDiscreteMinimum_work (Fin.last (J+1))
    (List.ofFn (fun j : Fin (J+1) => (if u≤t j then j.castSucc else Fin.last (J+1),4))) 4
    (by intro q hq; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq; rfl)
  simp only [List.length_ofFn] at h
  change _+2≤_
  omega

lemma countedDiscreteCategory_value (t : Fin (J+1) → ℝ) (u : ℝ) :
    (countedDiscreteCategory t u).1=orderedDurationIndex t u := by
  simp only [countedDiscreteCategory,countedDiscreteMinimum_value,List.map_ofFn,Function.comp_def,fold_min_ofFn]
  change min (Fin.last (J+1)) (orderedDurationIndex t u)=orderedDurationIndex t u
  exact min_eq_right (Fin.le_last _)

def countedValidationRank [Field K] [LinearOrder K] (m : ℕ) (ρ : K) : ℕ × ℕ :=
  let q := countedKnotScan (fun j : ℕ => (j:K)) ((m:K)*ρ) 0 m
  (q.1,q.2+3)

lemma countedValidationRank_work [Field K] [LinearOrder K] (m : ℕ) (ρ : K) :
    (countedValidationRank m ρ).2≤4*m+4 := Nat.add_le_add_right (countedKnotScan_work _ _ 0 m) 3

lemma countedValidationRank_value (m : ℕ) (hm : 0<m) (ρ : ℝ) (hρ : ρ∈Set.Ioc (0:ℝ) 1) :
    (countedValidationRank m ρ).1=validationQuantileRank m ρ := by
  rw [countedValidationRank,countedKnotScan_value]
  simp only [zero_add]
  have hpos : 0<(m:ℝ)*ρ := mul_pos (Nat.cast_pos.mpr hm) hρ.1
  have hbound : (m:ℝ)*ρ≤m := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hρ.2 (Nat.cast_nonneg m)
  have h := calibrationCrossing_bounds (fun j : ℕ => (j:ℝ)) ((m:ℝ)*ρ) m (by simpa using hpos) hbound
  exact ((Nat.ceil_eq_iff (by omega : calibrationCrossing (fun j : ℕ => (j:ℝ)) ((m:ℝ)*ρ) m≠0)).2
    ⟨h.2.2.1,h.2.2.2⟩).symm

def countedDiscreteSelection [Field K] [LinearOrder K] (c : Fin m → Fin (J+2)) (ρ : K) : Fin (J+1) × ℕ :=
  if hm : 0<m then
    let r := countedValidationRank m ρ
    let q := countedOrderStatistic (validationDescendingPosition m r.1 hm) c
    (validationPolicyIndex q.1,r.2+q.2+3)
  else (0,1)

lemma countedDiscreteSelection_value (c : Fin m → Fin (J+2)) (ρ : ℝ)
    (hρ : ρ∈Set.Ioc (0:ℝ) 1) :
    (countedDiscreteSelection c ρ).1=discreteSelectedPolicyIndex c ρ := by
  unfold countedDiscreteSelection discreteSelectedPolicyIndex discreteSelectedCategory countedDiscreteValidation
  split_ifs with hm
  · dsimp only
    rw [countedValidationRank_value m hm ρ hρ]
  · rfl

lemma countedDiscreteSelection_work [Field K] [LinearOrder K] (c : Fin m → Fin (J+2)) (ρ : K) :
    (countedDiscreteSelection c ρ).2≤8*(m+1)^2+4*m+7 := by
  unfold countedDiscreteSelection
  split_ifs with hm
  · have hR := countedValidationRank_work m ρ
    have hQ := countedOrderStatistic_work (validationDescendingPosition m (countedValidationRank m ρ).1 hm) c
    change (countedValidationRank m ρ).2+_+3≤_
    omega
  · change (1:ℕ)≤_
    omega

end ProphetSecretary.Statistics.Calibration
