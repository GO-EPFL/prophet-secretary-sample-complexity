import ProphetSecretary.Statistics.StandaloneBinaryKeyPlanner
import ProphetSecretary.Statistics.StandaloneBinaryPlannerScales
import ProphetSecretary.Statistics.BinaryKeyWorkPolynomial

/-! # Uniform resource bounds for general empirical independent-key planning -/

open MeasureTheory Set
namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Statistics.Calibration

def standaloneBinaryKeyWorkBound (n m B b r a : ℕ) : ℕ :=
  standaloneBinaryPlanWorkBound n m B+keyDoublePrecisionWork b+3+
    binaryKeyQueryWorkBound n m B m B B (2*b) r a+3+
      (2*a+1)*13^r*(4*n*b)

private structure KeyResourceShape where
  n : ℕ
  m : ℕ
  B : ℕ
  b : ℕ
  r : ℕ
  a : ℕ

private def keyResourceSize (s : KeyResourceShape) : ℕ := s.n+s.m+s.B+s.b+16^s.r+s.a+2

private lemma keyResourceSize_pos (s : KeyResourceShape) : 0<keyResourceSize s := by
  have hp := Nat.zero_le ((16:ℕ)^s.r)
  unfold keyResourceSize
  omega

private lemma keyResourceAdd {F G : KeyResourceShape → ℕ}
    (hF : HasPolynomialWorkBound keyResourceSize F) (hG : HasPolynomialWorkBound keyResourceSize G) :
    HasPolynomialWorkBound keyResourceSize (fun s => F s+G s) :=
  HasPolynomialWorkBound.add keyResourceSize_pos hF hG

local infixl:65 " +ₚ " => keyResourceAdd
local infixl:70 " *ₚ " => HasPolynomialWorkBound.mul
local infixr:80 " ^ₚ " => HasPolynomialWorkBound.pow

private lemma keyResource_polynomial :
    HasPolynomialWorkBound keyResourceSize
      (fun s => standaloneBinaryKeyWorkBound s.n s.m s.B s.b s.r s.a) := by
  let N := keyResourceSize
  let c := HasPolynomialWorkBound.const N
  have hs := HasPolynomialWorkBound.size N
  have hn : HasPolynomialWorkBound N KeyResourceShape.n := hs.of_le (fun s => by have hp := Nat.zero_le ((16:ℕ)^s.r); unfold N keyResourceSize; omega)
  have hm : HasPolynomialWorkBound N KeyResourceShape.m := hs.of_le (fun s => by have hp := Nat.zero_le ((16:ℕ)^s.r); unfold N keyResourceSize; omega)
  have hB : HasPolynomialWorkBound N KeyResourceShape.B := hs.of_le (fun s => by have hp := Nat.zero_le ((16:ℕ)^s.r); unfold N keyResourceSize; omega)
  have hb : HasPolynomialWorkBound N KeyResourceShape.b := hs.of_le (fun s => by have hp := Nat.zero_le ((16:ℕ)^s.r); unfold N keyResourceSize; omega)
  have ha : HasPolynomialWorkBound N KeyResourceShape.a := hs.of_le (fun s => by have hp := Nat.zero_le ((16:ℕ)^s.r); unfold N keyResourceSize; omega)
  have hExp : HasPolynomialWorkBound N (fun s => (13:ℕ)^s.r) := hs.of_le (fun s => by
    have hPow : (13:ℕ)^s.r≤16^s.r := Nat.pow_le_pow_left (by decide) _
    unfold N keyResourceSize
    omega)
  have hPlan : HasPolynomialWorkBound N (fun s => standaloneBinaryPlanWorkBound s.n s.m s.B) := by
    obtain ⟨C,d,h⟩ := standaloneBinaryTotalWorkBound_polynomial
    refine ⟨C,d,fun s => ?_⟩
    exact (show standaloneBinaryPlanWorkBound s.n s.m s.B≤
      standaloneBinaryTotalWorkBound s.n s.m s.B s.b s.r s.a by
        unfold standaloneBinaryTotalWorkBound; omega).trans (h _ _ _ _ _ _)
  have hDouble : HasPolynomialWorkBound N (fun s => keyDoublePrecisionWork s.b) := by
    simpa only [keyDoublePrecisionWork,PublicNaturalExpression.workUnit] using
      (c 3 *ₚ (c 200 *ₚ (c 3 *ₚ ((hb +ₚ c 1) +ₚ c 1) +ₚ c 3) ^ₚ 2)) +ₚ
        (c 9 *ₚ (hb +ₚ c 2)) +ₚ c 3
  have hQuery := binaryKeyQueryWorkBound_polynomial keyResourceSize_pos hn hm hB hm hB hB
    (c 2 *ₚ hb) ha hExp
  have hBits := (c 2 *ₚ ha +ₚ c 1) *ₚ hExp *ₚ (c 4 *ₚ hn *ₚ hb)
  exact hPlan +ₚ hDouble +ₚ c 3 +ₚ hQuery +ₚ c 3 +ₚ hBits

/-- All dimensions and tree metadata enter one polynomial with uniform coefficients. -/
theorem standaloneBinaryKeyWorkBound_polynomial :
    ∃ C d : ℕ,∀ n m B b r a,
      standaloneBinaryKeyWorkBound n m B b r a≤C*(n+m+B+b+16^r+a+2)^d := by
  obtain ⟨C,d,h⟩ := keyResource_polynomial
  exact ⟨C,d,fun n m B b r a => h ⟨n,m,B,b,r,a⟩⟩

/-- The actual binary counter and all reserved fair draws obey the same bound. -/
theorem countedBinaryStandaloneKeyQuery_total_work {n : ℕ}
    (rows : Vector (List BinaryRational) n) (x : ScalarPlannerListState n BinaryRational)
    (h p : BinaryRational) (m B : ℕ) (hB : 2≤B)
    (hRows : ∀ i,(rows.get i).length≤m) (hy : ∀ i a,a∈rows.get i → RationalHeight a.value B)
    (hx : x.1.Nodup) (hu : RationalHeight x.2.1.value B) (hz : RationalHeight x.2.2.value B)
    (hh : RationalHeight h.value B) (hp : RationalHeight p.value B)
    (seed : StandaloneBinaryKeySeed n (countedBinaryStandaloneKeyPlan rows x h p)) :
    let old := countedBinaryStandalonePlan rows x h p
    let q := countedBinaryStandaloneKeyPlan rows x h p
    (countedBinaryStandaloneKeyQuery rows x h p seed).work+scalarKeyFairReads q.precision q.level seed≤
      standaloneBinaryKeyWorkBound n m B old.precision old.level old.halfCopies := by
  dsimp only
  have hw := countedBinaryStandaloneKeyQuery_work rows x h p m B hB hRows hy hx hu hz hh hp seed
  simp only [countedBinaryStandaloneKeyPlan_precision,countedBinaryStandaloneKeyPlan_level,
    countedBinaryStandaloneKeyPlan_halfCopies] at hw
  have hb := scalarKeyFairReads_le
    (countedBinaryStandaloneKeyPlan rows x h p).precision
    (countedBinaryStandaloneKeyPlan rows x h p).level seed
  have hRight : (2*(countedBinaryStandaloneKeyPlan rows x h p).halfCopies+1)*
      13^(countedBinaryStandaloneKeyPlan rows x h p).level*
      (2*n*(countedBinaryStandaloneKeyPlan rows x h p).precision)=
      (2*(countedBinaryStandalonePlan rows x h p).halfCopies+1)*
        13^(countedBinaryStandalonePlan rows x h p).level*(4*n*(countedBinaryStandalonePlan rows x h p).precision) := by
    rw [countedBinaryStandaloneKeyPlan_precision,countedBinaryStandaloneKeyPlan_level,
      countedBinaryStandaloneKeyPlan_halfCopies]
    ring
  exact Nat.add_le_add hw (hb.trans_eq hRight)

/-- Explicit work bounds for all positive empirical counts. The
coefficient and degree are independent of the row lengths and data. -/
theorem standaloneBinaryKeyWork_exponential_polynomial :
    ∃ C d : ℕ, ∀ {n : ℕ} {k : Fin n → ℕ} [∀ i, NeZero (k i)]
      (y : (i : Fin n) → Fin (k i) → BinaryRational) (hy : ∀ i j, 0≤((y i j).value:ℝ))
      (x : ScalarPlannerListState n BinaryRational) (_ : x.1.Nodup) (h p : BinaryRational)
      (_ : (h.value:ℝ)∈Ioo (0:ℝ) 1) (_ : (p.value:ℝ)∈Ioo (0:ℝ) (1/2)) (m B : ℕ),
      let L := (empiricalPlannerInstance (fun i j => ((y i j).value:ℝ)) hy).positiveCount
      let q := countedBinaryStandalonePlan (plannerStoredRows y) x h p
      (standaloneBinaryKeyWorkBound n m B q.precision q.level q.halfCopies:ℝ) ≤
        C*Real.exp ((4*(d:ℝ))*L)*(standaloneBinaryInputSize n m B (h.value:ℝ) (p.value:ℝ))^d := by
  obtain ⟨C,d,hBound⟩ := standaloneBinaryKeyWorkBound_polynomial
  let K : ℕ := 6400^4*2^8+100
  refine ⟨C*K^d,16*d,fun {n k} _ y hy x hx h p hh hp m B => ?_⟩
  dsimp only
  let L := (empiricalPlannerInstance (fun i j => ((y i j).value:ℝ)) hy).positiveCount
  let q := countedBinaryStandalonePlan (plannerStoredRows y) x h p
  let S := standaloneBinaryInputSize n m B (h.value:ℝ) (p.value:ℝ)
  have hs := standaloneBinarySchedule_size y hy x hx h p hh hp m B
  dsimp only at hs
  have hb := hBound n m B q.precision q.level q.halfCopies
  have hR : (standaloneBinaryKeyWorkBound n m B q.precision q.level q.halfCopies:ℝ)≤
      (C:ℝ)*((n+m+B+q.precision+16^q.level+q.halfCopies+2:ℕ):ℝ)^d := by exact_mod_cast hb
  have hPow : ((Real.exp (4*L))^((16:ℕ)*d)) = Real.exp ((4*((16*d:ℕ):ℝ))*L) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ _ := hR
    _ ≤ (C:ℝ)*((K:ℝ)*(S*Real.exp (4*L))^16)^d := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simpa only [K,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,S,L,q] using hs
    _ = _ := by
      rw [mul_pow,←pow_mul,mul_pow,hPow]
      push_cast
      ac_rfl


/-- `thm:scalar-planner` for the independent-key binary implementation.
The coefficients are fixed before the dimension, empirical rows and input
precision. Both native work and the complete fair-bit budget are included. -/
theorem standaloneBinaryKeyScalarPlanner :
    ∃ C d : ℕ,∀ {n : ℕ} {k : Fin n → ℕ} [∀ i,NeZero (k i)]
      (y : (i : Fin n) → Fin (k i) → BinaryRational)
      (hy : ∀ i j,0≤((y i j).value:ℝ)) (_ : ∀ i j,((y i j).value:ℝ)≤1)
      (x : ScalarPlannerListState n BinaryRational) (_ : scalarKeyValid x)
      (_ : (x.2.1.value:ℝ)∈Icc (0:ℝ) 1) (_ : (x.2.2.value:ℝ)∈Icc (0:ℝ) 4)
      (h p : BinaryRational) (_ : (h.value:ℝ)∈Ioo (0:ℝ) 1) (_ : (p.value:ℝ)∈Ioo (0:ℝ) (1/2))
      (m B : ℕ) (_ : 2≤B) (_ : ∀ i,k i≤m) (_ : ∀ i j,RationalHeight (y i j).value B)
      (_ : RationalHeight x.2.1.value B) (_ : RationalHeight x.2.2.value B)
      (_ : RationalHeight h.value B) (_ : RationalHeight p.value B),
      let rows := plannerStoredRows y
      let plan := countedBinaryStandaloneKeyPlan rows x h p
      let Q := empiricalPlannerInstance (fun i j => ((y i j).value:ℝ)) hy
      let v := Q.continuationValue x.1.toFinset (x.2.1.value:ℝ) 1 (x.2.2.value:ℝ)
      let est := fun seed : StandaloneBinaryKeySeed n plan =>
        ((countedBinaryStandaloneKeyQuery rows x h p seed).value.value:ℝ)
      Measurable est ∧ (standaloneBinaryKeySeedLaw n plan).real
        {seed | (h.value:ℝ)< |est seed-v|}≤(p.value:ℝ) ∧
      ∀ seed : StandaloneBinaryKeySeed n plan,
        ((countedBinaryStandaloneKeyQuery rows x h p seed).work+
          scalarKeyFairReads plan.precision plan.level seed:ℝ)≤
          C*Real.exp ((4*(d:ℝ))*Q.positiveCount)*
            (standaloneBinaryInputSize n m B (h.value:ℝ) (p.value:ℝ))^d := by
  obtain ⟨C,d,hBound⟩ := standaloneBinaryKeyWork_exponential_polynomial
  refine ⟨C,d,fun {n k} _ y hy hcap x hx hu hz h p hh hp m B hB hk hY hU hZ hH hP => ?_⟩
  dsimp only
  let rows := plannerStoredRows y
  let plan := countedBinaryStandaloneKeyPlan rows x h p
  let Q := empiricalPlannerInstance (fun i j => ((y i j).value:ℝ)) hy
  let v := Q.continuationValue x.1.toFinset (x.2.1.value:ℝ) 1 (x.2.2.value:ℝ)
  have hC := countedBinaryStandaloneKeyQuery_correct y hy hcap x hx h p hh hp m B hB hk hY hU hZ
  dsimp only at hC
  have hV : scalarPlannerValue (fun i j => ((y i j).value:ℝ)) hy
      (scalarPlannerListInterpret (scalarPlannerStateRatCast (scalarPlannerStateValueMap BinaryRational.value x)))=v :=
    scalarPlannerValue_eq_continuation _ _ _ hu hz
  rw [hV] at hC
  refine ⟨hC.1,hC.2.1,?_⟩
  intro seed
  have hRows (i : Fin n) : (rows.get i).length≤m := by simpa only [rows,plannerStoredRows_get,List.length_ofFn] using hk i
  have hData (i : Fin n) (a : BinaryRational) (ha : a∈rows.get i) : RationalHeight a.value B := by
    rw [show rows.get i=List.ofFn (y i) from plannerStoredRows_get y i] at ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hY i j
  have hW := countedBinaryStandaloneKeyQuery_total_work rows x h p m B hB hRows hData hx.1 hU hZ hH hP seed
  simpa only [Nat.cast_add] using (Nat.cast_le.mpr hW).trans (hBound y hy x hx.1 h p hh hp m B)

end ProphetSecretary.Statistics
