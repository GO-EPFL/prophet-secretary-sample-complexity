import ProphetSecretary.Statistics.StandaloneBinaryPlanner
import ProphetSecretary.Statistics.BinaryKeyPlannerGuarantee
import ProphetSecretary.Statistics.BinaryNaturalExpressions

/-!
# General empirical planning with binary independent keys

The empirical weight determines a conservative public depth and confidence
count. Doubling the computed dyadic precision supplies the independent-key
rounding tolerance. The query itself uses the six-copy independent-key
recursion and its literal product fair-bit law.
-/

open MeasureTheory Set
namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability ProphetSecretary.Statistics.Calibration

variable {n : ℕ} {k : Fin n→ℕ}

def countedKeyDoublePrecision (b : ℕ) : ℕ×ℕ :=
  (PublicNaturalExpression.add (.literal b) (.literal b)).run

@[simp] lemma countedKeyDoublePrecision_value (b : ℕ) : (countedKeyDoublePrecision b).1=2*b := by
  simp only [countedKeyDoublePrecision,PublicNaturalExpression.run_value,PublicNaturalExpression.value]
  omega

def keyDoublePrecisionWork (b : ℕ) : ℕ :=
  3*PublicNaturalExpression.workUnit 3 (b+1)+9*(b+2)+3

lemma countedKeyDoublePrecision_work (b : ℕ) :
    (countedKeyDoublePrecision b).2≤keyDoublePrecisionWork b := by
  have hLen : b.bits.length≤b+1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=b))).trans (by omega)
  have hW := PublicNaturalExpression.run_work (PublicNaturalExpression.add (.literal b) (.literal b))
    3 (b+1) ⟨hLen,hLen⟩ (by change (3:ℕ)≤3; omega)
  exact hW.trans (by unfold keyDoublePrecisionWork; omega)

@[irreducible] def doubleStandaloneKeyPrecision (a : BinaryPublicSearchResult) : BinaryPublicSearchResult :=
  let b := countedKeyDoublePrecision a.precision
  {a with precision := b.1,work := a.work+b.2+3}

lemma doubleStandaloneKeyPrecision_level (a : BinaryPublicSearchResult) :
    (doubleStandaloneKeyPrecision a).level=a.level := by unfold doubleStandaloneKeyPrecision; rfl
lemma doubleStandaloneKeyPrecision_precision (a : BinaryPublicSearchResult) :
    (doubleStandaloneKeyPrecision a).precision=2*a.precision := by
  unfold doubleStandaloneKeyPrecision
  exact countedKeyDoublePrecision_value _
lemma doubleStandaloneKeyPrecision_halfCopies (a : BinaryPublicSearchResult) :
    (doubleStandaloneKeyPrecision a).halfCopies=a.halfCopies := by unfold doubleStandaloneKeyPrecision; rfl
lemma doubleStandaloneKeyPrecision_work (a : BinaryPublicSearchResult) :
    (doubleStandaloneKeyPrecision a).work=a.work+(countedKeyDoublePrecision a.precision).2+3 := by
  unfold doubleStandaloneKeyPrecision
  rfl

def countedBinaryStandaloneKeyPlan (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational) : BinaryPublicSearchResult :=
  doubleStandaloneKeyPrecision (countedBinaryStandalonePlan rows x h p)

lemma countedBinaryStandaloneKeyPlan_level (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational) :
    (countedBinaryStandaloneKeyPlan rows x h p).level=(countedBinaryStandalonePlan rows x h p).level :=
  doubleStandaloneKeyPrecision_level _
lemma countedBinaryStandaloneKeyPlan_precision (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational) :
    (countedBinaryStandaloneKeyPlan rows x h p).precision=2*(countedBinaryStandalonePlan rows x h p).precision :=
  doubleStandaloneKeyPrecision_precision _
lemma countedBinaryStandaloneKeyPlan_halfCopies (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational) :
    (countedBinaryStandaloneKeyPlan rows x h p).halfCopies=(countedBinaryStandalonePlan rows x h p).halfCopies :=
  doubleStandaloneKeyPrecision_halfCopies _
lemma countedBinaryStandaloneKeyPlan_work_eq (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational) :
    (countedBinaryStandaloneKeyPlan rows x h p).work=(countedBinaryStandalonePlan rows x h p).work+
      (countedKeyDoublePrecision (countedBinaryStandalonePlan rows x h p).precision).2+3 :=
  doubleStandaloneKeyPrecision_work _

abbrev StandaloneBinaryKeySeed (n : ℕ) (q : BinaryPublicSearchResult) :=
  Fin (2*q.halfCopies+1)→SixSampleTree (IndependentKeyFairSeed n q.precision) q.level

noncomputable def standaloneBinaryKeySeedLaw (n : ℕ) (q : BinaryPublicSearchResult) :
    Measure (StandaloneBinaryKeySeed n q) :=
  Measure.pi (fun _ => sixSampleTreeLaw (independentKeyFairSeedLaw n q.precision) q.level)

instance (n : ℕ) (q : BinaryPublicSearchResult) : IsProbabilityMeasure (standaloneBinaryKeySeedLaw n q) := by
  unfold standaloneBinaryKeySeedLaw
  infer_instance

def countedBinaryStandaloneKeyQuery (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational)
    (seed : StandaloneBinaryKeySeed n (countedBinaryStandaloneKeyPlan rows x h p)) : MedianCopiesResult BinaryRational :=
  let s := countedBinaryStandaloneKeyPlan rows x h p
  let q := countedBinaryKeyQueryAtLevel rows x s.precision s.level s.halfCopies seed
  {q with work := s.work+q.work+3}

lemma countedBinaryStandaloneKeyQuery_value (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational)
    (seed : StandaloneBinaryKeySeed n (countedBinaryStandaloneKeyPlan rows x h p)) :
    (countedBinaryStandaloneKeyQuery rows x h p seed).value=
      (countedBinaryKeyQueryAtLevel rows x (countedBinaryStandaloneKeyPlan rows x h p).precision
        (countedBinaryStandaloneKeyPlan rows x h p).level (countedBinaryStandaloneKeyPlan rows x h p).halfCopies seed).value := rfl

lemma doubledPrecision_keyGrid {β h : ℝ} (hβ : 1≤β) (hh : h∈Ioo (0:ℝ) 1) (n b : ℕ)
    (hOld : β*((10*(n:ℝ)+4)/(3*((2^b:ℕ):ℝ)))≤h/4) :
    β*(4+((n:ℝ)+1)^2)/h≤((2^(2*b):ℕ):ℝ) := by
  let a := β/h
  let Q : ℝ := ((2^b:ℕ):ℝ)
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have ha : 1≤a := (one_le_div hh.1).mpr (by linarith only [hβ,hh.2])
  have hScaled : β*(10*(n:ℝ)+4)≤(h/4)*(3*Q) := by
    exact (div_le_iff₀ (by positivity : (0:ℝ)<3*Q)).mp (by simpa only [mul_div_assoc] using hOld)
  have hLow : 2*a*((n:ℝ)+2)≤Q := by
    rw [show 2*a*((n:ℝ)+2)=(2*β*((n:ℝ)+2))/h by dsimp [a]; ring]
    apply (div_le_iff₀ hh.1).mpr
    have hProduct : 0≤β*(n:ℝ) := mul_nonneg (by linarith only [hβ]) hn
    nlinarith only [hScaled,hProduct,hβ]
  have hA : a≤a^2 := by nlinarith only [ha]
  have hN : 4+((n:ℝ)+1)^2≤4*((n:ℝ)+2)^2 := by nlinarith only [hn]
  have hRoot : a*(4+((n:ℝ)+1)^2)≤(2*a*((n:ℝ)+2))^2 := by
    calc
      _ ≤ a*(4*((n:ℝ)+2)^2) := mul_le_mul_of_nonneg_left hN (by linarith only [ha])
      _ ≤ a^2*(4*((n:ℝ)+2)^2) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = _ := by ring
  have hBound := hRoot.trans (pow_le_pow_left₀ (by positivity) hLow 2)
  have hPow : ((2^(2*b):ℕ):ℝ)=Q^2 := by
    dsimp [Q]
    rw [show 2*b=b*2 by omega,pow_mul,Nat.cast_pow]
  rw [hPow]
  calc
    β*(4+((n:ℝ)+1)^2)/h = a*(4+((n:ℝ)+1)^2) := by dsimp [a]; ring
    _ ≤ Q^2 := hBound

/-- The empirically computed metadata meets the independent-key stochastic
and rounding conditions without a bound on the positive count. -/
theorem countedBinaryStandaloneKeyPlan_spec (y : (i : Fin n)→Fin (k i)→BinaryRational)
    (x : ScalarPlannerListState n BinaryRational) (hx : x.1.Nodup) (h p : BinaryRational)
    (hh : (h.value:ℝ)∈Ioo (0:ℝ) 1) (hp : (p.value:ℝ)∈Ioo (0:ℝ) 1)
    (HC : ∃ j : ℕ,(1/4:ℚ)^j≤p.value) :
    let yR := fun i j => ((y i j).value:ℝ)
    let β := scalarPlannerWeight yR x.1.toFinset
    let q := countedBinaryStandaloneKeyPlan (plannerStoredRows y) x h p
    β^2*(1/3:ℝ)^q.level/16≤((h.value:ℝ)/2)^2/64 ∧
      β*(4+((n:ℝ)+1)^2)/(h.value:ℝ)≤((2^q.precision:ℕ):ℝ) ∧
      q.halfCopies=(countedConfidenceLevel p.value HC).1 := by
  dsimp only
  let yR := fun i j => ((y i j).value:ℝ)
  let β := scalarPlannerWeight yR x.1.toFinset
  let old := countedBinaryStandalonePlan (plannerStoredRows y) x h p
  have hβ : 1≤β := scalarPlannerWeight_ge_one yR x.1.toFinset
  have hh2 : (h.value:ℝ)/2∈Ioo (0:ℝ) 1 := ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hs := countedBinaryStandalonePlan_spec y x hx h p hh hp HC
  let H := scalarPlannerPrecision_exists hβ hh2
  let G := exists_confidence_level (plannerGridTolerance_pos n (zero_lt_one.trans_le hβ) hh.1)
    (plannerGridTolerance_lt_one n hβ hh.2.le)
  have hLevel : old.level=(countedScalarPlannerLevel β ((h.value:ℝ)/2) H).1 := hs.1
  have hPrecision : old.precision=(countedPlannerBitPrecision n β (h.value:ℝ) G).1 := hs.2.1
  have hOldR : 25*β^2*(1/2:ℝ)^old.level≤((h.value:ℝ)/2)^2/64 := by
    rw [hLevel]
    exact countedScalarPlannerLevel_error hβ hh2 _
  have hOldGrid : β*((10*(n:ℝ)+4)/(3*((2^old.precision:ℕ):ℝ)))≤(h.value:ℝ)/4 := by
    rw [hPrecision]
    exact (countedPlannerBitPrecision_correct n hβ hh.1 hh.2.le _).2.1
  rw [countedBinaryStandaloneKeyPlan_level,countedBinaryStandaloneKeyPlan_precision,countedBinaryStandaloneKeyPlan_halfCopies]
  refine ⟨?_,doubledPrecision_keyGrid hβ hh n old.precision hOldGrid,hs.2.2⟩
  have hPow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)≤1/2) old.level
  have hScale := mul_le_mul_of_nonneg_left hPow (sq_nonneg β)
  have hNonnegative : 0≤β^2*(1/2:ℝ)^old.level := by positivity
  nlinarith only [hOldR,hScale,hNonnegative]

/-- Measured work of the cached public metadata and the actual key query. -/
theorem countedBinaryStandaloneKeyQuery_work (rows : Vector (List BinaryRational) n)
    (x : ScalarPlannerListState n BinaryRational) (h p : BinaryRational) (m B : ℕ) (hB : 2≤B)
    (hRows : ∀ i,(rows.get i).length≤m) (hy : ∀ i a,a∈rows.get i → RationalHeight a.value B)
    (hx : x.1.Nodup) (hu : RationalHeight x.2.1.value B) (hz : RationalHeight x.2.2.value B)
    (hh : RationalHeight h.value B) (hp : RationalHeight p.value B)
    (seed : StandaloneBinaryKeySeed n (countedBinaryStandaloneKeyPlan rows x h p)) :
    let old := countedBinaryStandalonePlan rows x h p
    let s := countedBinaryStandaloneKeyPlan rows x h p
    (countedBinaryStandaloneKeyQuery rows x h p seed).work≤
      standaloneBinaryPlanWorkBound n m B+keyDoublePrecisionWork old.precision+3+
        binaryKeyQueryWorkBound n m B m B B s.precision s.level s.halfCopies+3 := by
  dsimp only
  let old := countedBinaryStandalonePlan rows x h p
  let s := countedBinaryStandaloneKeyPlan rows x h p
  have hPlan := countedBinaryStandalonePlan_work rows x h p m B hB hRows hy hx hu hz hh hp
  have hDouble := countedKeyDoublePrecision_work old.precision
  have hStart : s.work≤standaloneBinaryPlanWorkBound n m B+keyDoublePrecisionWork old.precision+3 := by
    rw [countedBinaryStandaloneKeyPlan_work_eq]
    exact Nat.add_le_add_right (Nat.add_le_add hPlan hDouble) 3
  have hQuery := countedBinaryKeyQueryAtLevel_work rows x s.precision s.level s.halfCopies s.level m B m B B
    seed le_rfl Nat.lt_two_pow_self.le hRows hy hx hu hz hB
  exact Nat.add_le_add_right (Nat.add_le_add hStart hQuery) 3

variable [∀ i, NeZero (k i)]

/-- General empirical scalar planning on the literal independent fair-key
six-copy trees, with no positive-count cutoff. -/
theorem countedBinaryStandaloneKeyQuery_correct (y : (i : Fin n)→Fin (k i)→BinaryRational)
    (hy : ∀ i j,0≤((y i j).value:ℝ)) (hcap : ∀ i j,((y i j).value:ℝ)≤1)
    (x : ScalarPlannerListState n BinaryRational) (hx : scalarKeyValid x) (h p : BinaryRational)
    (hh : (h.value:ℝ)∈Ioo (0:ℝ) 1) (hp : (p.value:ℝ)∈Ioo (0:ℝ) (1/2))
    (m B : ℕ) (hB : 2≤B) (hk : ∀ i,k i≤m) (hY : ∀ i j,RationalHeight (y i j).value B)
    (hu : RationalHeight x.2.1.value B) (hz : RationalHeight x.2.2.value B) :
    let plan := countedBinaryStandaloneKeyPlan (plannerStoredRows y) x h p
    let Q := countedBinaryStandaloneKeyQuery (plannerStoredRows y) x h p
    let v := scalarPlannerValue (fun i j => ((y i j).value:ℝ)) hy
      (scalarPlannerListInterpret (scalarPlannerStateRatCast (scalarPlannerStateValueMap BinaryRational.value x)))
    Measurable (fun seed => ((Q seed).value.value:ℝ)) ∧
      (standaloneBinaryKeySeedLaw n plan).real {seed | (h.value:ℝ)< |((Q seed).value.value:ℝ)-v|}≤(p.value:ℝ) ∧
      ∀ seed : StandaloneBinaryKeySeed n plan,scalarKeyFairReads plan.precision plan.level seed≤
        (2*plan.halfCopies+1)*13^plan.level*(2*n*plan.precision) := by
  dsimp only
  let rows := plannerStoredRows y
  let plan := countedBinaryStandaloneKeyPlan rows x h p
  let yR := fun i j => ((y i j).value:ℝ)
  let xR := scalarPlannerListInterpret (scalarPlannerStateRatCast (scalarPlannerStateValueMap BinaryRational.value x))
  let v := scalarPlannerValue yR hy xR
  have hp1 : (p.value:ℝ)<1 := hp.2.trans (by norm_num)
  let HC := (exists_quarter_pow_le_ratCast p.value).mp (exists_confidence_level hp.1 hp1)
  have hs := countedBinaryStandaloneKeyPlan_spec y x hx.1 h p hh ⟨hp.1,hp1⟩ HC
  have hQ := countedBinaryKeyQueryAtLevel_correct y hy hcap x hx plan.precision plan.level
    (h.value:ℝ) p.value hh.1 hp.1 hp1 HC hs.1 hs.2.1 m B m B B hk Nat.lt_two_pow_self.le hY hu hz hB
  have hTransfer (a : ℕ) (ha : a=(countedConfidenceLevel p.value HC).1) :
      let Q := countedBinaryKeyQueryAtLevel rows x plan.precision plan.level a
      Measurable (fun seed => ((Q seed).value.value:ℝ)) ∧
        (Measure.pi (fun _ : Fin (2*a+1) => sixSampleTreeLaw
          (independentKeyFairSeedLaw n plan.precision) plan.level)).real
          {seed | (h.value:ℝ)< |((Q seed).value.value:ℝ)-v|}≤(p.value:ℝ) ∧
        ∀ seed : Fin (2*a+1)→SixSampleTree (IndependentKeyFairSeed n plan.precision) plan.level,scalarKeyFairReads plan.precision plan.level seed≤(2*a+1)*13^plan.level*(2*n*plan.precision) := by
    subst a
    exact ⟨hQ.1,hQ.2.1,fun seed => (hQ.2.2 seed).2⟩
  exact hTransfer plan.halfCopies hs.2.2

end ProphetSecretary.Statistics
