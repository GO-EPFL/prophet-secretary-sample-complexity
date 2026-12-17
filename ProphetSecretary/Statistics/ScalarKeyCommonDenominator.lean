import ProphetSecretary.Statistics.ScalarKeyDenominator

/-!
# One common denominator for every weighted recursion level

The remaining level bounds how many additional dyadic fractions can enter
the horizon. All branches use the same input-dependent denominator; its
exponent depends on the level, not on the total tree size.
-/

open scoped BigOperators
namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability
variable {n : ℕ}

private lemma weightDenominator_dvd_coefficient (rows : Vector (List ℚ) n) (p : Fin n→ℚ) :
    keyWeightDenominator p∣keyCoefficientDenominator rows p :=
  ⟨keyObservationDenominator rows*(24*keyPositiveDenominator rows),by unfold keyCoefficientDenominator; ring⟩

lemma countedScalarPlannerFrame_commonDenominator (rows : Vector (List ℚ) n) (p : Fin n→ℚ)
    (u z : ℚ) (b R r : ℕ) (x : ScalarPlannerListState n ℚ) (hx : x.1.Nodup)
    (hu : DenominatorDivides x.2.1 (u.den*2^((R-r)*b))) (hz : DenominatorDivides x.2.2 z.den) :
    DenominatorDivides (countedScalarPlannerFrame p x).1.emptyValue (keyCommonDenominator rows p u z b R) ∧
      DenominatorDivides (countedScalarPlannerFrame p x).1.offset (keyCommonDenominator rows p u z b R) := by
  let U := u.den*2^((R-r)*b)
  let frame := (countedScalarPlannerFrame p x).1
  have hU : DenominatorDivides frame.time U := hu.unitClamp
  have hZ : DenominatorDivides frame.durationWeight z.den := hz.durationClamp
  have hWait : DenominatorDivides frame.emptyValue (z.den*U) := hZ.mul hU
  have hHorizon : z.den*U∣z.den*u.den*2^(R*b) := by
    dsimp only [U]
    rw [←Nat.mul_assoc]
    exact Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow 2 (Nat.mul_le_mul_right b (Nat.sub_le R r)))
  have hLarge : z.den*u.den*2^(R*b)∣keyCommonDenominator rows p u z b R :=
    ⟨keyCoefficientDenominator rows p,by unfold keyCommonDenominator; ring⟩
  have hβ := key_weight_inv_den_dvd p frame.active (countedScalarPlannerFrame_active_nodup p x hx)
  have hOffset := hWait.mul hβ
  have hProduct : (z.den*U)*keyWeightDenominator p∣keyCommonDenominator rows p u z b R := by
    rw [show (z.den*U)*keyWeightDenominator p=keyWeightDenominator p*(z.den*U) by ring]
    exact Nat.mul_dvd_mul (weightDenominator_dvd_coefficient rows p) hHorizon
  exact ⟨hWait.mono (hHorizon.trans hLarge),hOffset.mono hProduct⟩

lemma gridPoint_denominator (b : ℕ) (j : Fin (2^b)) :
    DenominatorDivides (gridPoint (K:=ℚ) (2^b) j) (2^b) := by
  simpa only [gridPoint,div_eq_mul_inv,one_mul] using
    (denominatorDivides_natCast j.val 1).mul (denominatorDivides_inv_nat (2^b))

lemma countedIndependentKeySampler_fraction_denominator (p : Fin n→ℚ) (l : List (Fin n))
    (s : (Fin n→ℚ)×(Fin n→ℚ)) (b : ℕ) (hs : ∀ i,DenominatorDivides (s.2 i) (2^b)) :
    DenominatorDivides (countedIndependentKeySampler p l s).1.2.1 (2^b) := by
  unfold countedIndependentKeySampler
  dsimp only
  split
  · exact denominatorDivides_zero _
  · rename_i i _
    exact hs i

lemma countedIndependentKeyFairSeed_fraction_denominator (b : ℕ) (s : IndependentKeyFairSeed n b) (i : Fin n) :
    DenominatorDivides ((countedIndependentKeyFairSeed b s).1.2 i) (2^b) :=
  gridPoint_denominator b (countedFairBitsIndex b (s.2 i)).1

/-- The actual counted key recursion has denominator dividing `D^(r+1)`.
Its seed premise is discharged by literal finite fair words below. -/
theorem countedScalarKeyRecursion_commonDenominator {Seed : Type*}
    (rows : Vector (List ℚ) n) (p : Fin n→ℚ) (hp : ∀ i,0≤p i)
    (F : Seed→((Fin n→ℚ)×(Fin n→ℚ))) (b R : ℕ)
    (hF : ∀ s i,DenominatorDivides ((F s).2 i) (2^b))
    (u z : ℚ) (r : ℕ) (hr : r≤R) (x : ScalarPlannerListState n ℚ) (hx : x.1.Nodup)
    (hu : DenominatorDivides x.2.1 (u.den*2^((R-r)*b))) (hz : DenominatorDivides x.2.2 z.den)
    (t : SixSampleTree Seed r) :
    DenominatorDivides ((countedScalarKeyRecursion rows p).sixEstimate r x (sixSampleTreeMap F r t)).1
      ((keyCommonDenominator rows p u z b R)^(r+1)) := by
  let P := (countedScalarKeyRecursion rows p).toRecursion.mapSeed F
  let D := keyCommonDenominator rows p u z b R
  let G := fun j (q : ScalarPlannerListState n ℚ) => q.1.Nodup ∧
    DenominatorDivides q.2.1 (u.den*2^((R-j)*b)) ∧ DenominatorDivides q.2.2 z.den
  have hSix : 6∣D := by
    refine ⟨4*keyObservationDenominator rows*keyWeightDenominator p*keyPositiveDenominator rows*(z.den*u.den*2^(R*b)),?_⟩
    dsimp only [D,keyCommonDenominator,keyCoefficientDenominator]
    ring
  have hSample (q : ScalarPlannerListState n ℚ) (hq : q.1.Nodup) (s : Seed) :
      (P.sample q s).2.2.Nodup ∧ DenominatorDivides (P.sample q s).2.1 (2^b) :=
    ⟨countedIndependentKeySampler_nodup p _ (countedScalarPlannerFrame_active_nodup p q hq) (F s),
      countedIndependentKeySampler_fraction_denominator p _ (F s) b (hF s)⟩
  have hBase (j : ℕ) (q : ScalarPlannerListState n ℚ) (_ : j≤R) (hq : G j q) :
      DenominatorDivides (P.emptyValue q) D ∧ DenominatorDivides (P.offset q) D :=
    countedScalarPlannerFrame_commonDenominator rows p u z b R j q hq.1 hq.2.1 hq.2.2
  have hPay (j : ℕ) (q : ScalarPlannerListState n ℚ) (s : Seed) (a : ℚ) (A : ℕ) (_ : j≤R)
      (hq : G j q) (ha : DenominatorDivides a (D^A)) :
      DenominatorDivides ((1/24:ℚ)*P.payoff q (P.sample q s) a) (D^(A+1)) :=
    countedScalarKeyPayoff_scaled_den rows p hp (P.sample q s) (hSample q hq.1 s).1 u z b R A a ha
  have hLower (j l : ℕ) (q : ScalarPlannerListState n ℚ) (hl : l≤j) (hq : G j q) : G l q := by
    have hExp := Nat.mul_le_mul_right b (show R-j≤R-l by omega)
    exact ⟨hq.1,hq.2.1.mono (Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow 2 hExp)),hq.2.2⟩
  have hChild (j : ℕ) (q : ScalarPlannerListState n ℚ) (s : Seed) (l : ℕ) (hj : j≤R)
      (hq : G j q) (_ : P.isEmpty q=false) (hl : l<j) : G l (P.child q (P.sample q s)) := by
    have hs := hSample q hq.1 s
    have hTime := hq.2.1.unitClamp.mul hs.2.unitClamp
    have hExp : (R-j)*b+b≤(R-l)*b := by
      have h := Nat.mul_le_mul_right b (show R-j+1≤R-l by omega)
      simpa only [Nat.add_mul,Nat.one_mul] using h
    have hDvd : (u.den*2^((R-j)*b))*2^b∣u.den*2^((R-l)*b) := by
      rw [Nat.mul_assoc,←pow_add]
      exact Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow 2 hExp)
    exact ⟨hs.1,hTime.mono hDvd,hq.2.2.durationClamp⟩
  rw [CountedPlannerRecursion.sixEstimate_value,←sixSampleEstimate_mapSeed]
  exact sixSampleEstimate_denominator P G R D hSix hBase hPay hLower hChild r hr x ⟨hx,hu,hz⟩ t

variable {k : Fin n→ℕ}

def keyEmpiricalProbabilities (y : (i : Fin n)→Fin (k i)→ℚ) : Fin n→ℚ :=
  plannerProbabilityRead (countedPlannerProbabilities (plannerStoredRows y)).1

lemma keyEmpiricalProbabilities_nonnegative (y : (i : Fin n)→Fin (k i)→ℚ) :
    ∀ i,0≤keyEmpiricalProbabilities y i := by
  intro i
  rw [keyEmpiricalProbabilities,countedPlannerProbabilities_ofFn]
  unfold empiricalPositiveProbability
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every weighted recursive output, for every actual finite fair-word tree,
has the manuscript's common-denominator exponent. -/
theorem countedScalarKeyEstimate_commonDenominator (y : (i : Fin n)→Fin (k i)→ℚ)
    (b R : ℕ) (x : ScalarPlannerListState n ℚ) (hx : x.1.Nodup)
    (t : SixSampleTree (IndependentKeyFairSeed n b) R) :
    let rows := plannerStoredRows y
    let p := keyEmpiricalProbabilities y
    let D := keyCommonDenominator rows p x.2.1 x.2.2 b R
    0<D ∧ DenominatorDivides
      ((countedScalarKeyRecursion rows p).sixEstimate R x
        (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) R t)).1 (D^(R+1)) := by
  dsimp only
  have hp := keyEmpiricalProbabilities_nonnegative y
  refine ⟨keyCommonDenominator_pos _ _ hp _ _ _ _,?_⟩
  apply countedScalarKeyRecursion_commonDenominator (plannerStoredRows y) (keyEmpiricalProbabilities y) hp
    (fun s => (countedIndependentKeyFairSeed b s).1) b R
    (countedIndependentKeyFairSeed_fraction_denominator b) x.2.1 x.2.2 R le_rfl x hx ?_ dvd_rfl t
  simpa only [Nat.sub_self,zero_mul,pow_zero,mul_one] using
    (show DenominatorDivides x.2.1 x.2.1.den from dvd_rfl)

end ProphetSecretary.Statistics
