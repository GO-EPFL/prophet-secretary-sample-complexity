import ProphetSecretary.Statistics.ScalarKeyWork
import ProphetSecretary.Statistics.ScalarPlannerRationalHeight
import ProphetSecretary.Statistics.IndependentKeyFairSeed
import ProphetSecretary.Analysis.SixSampleRationalHeight
import ProphetSecretary.Analysis.SixSampleSeedMap

/-! # Rational representation bounds for the independent-key recursion -/

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ}

lemma countedIndependentKeySampler_fraction_height (p : Fin n → ℚ) (l : List (Fin n))
    (s : (Fin n → ℚ) × (Fin n → ℚ)) (b : ℕ) (hs : ∀ i,RationalHeight (s.2 i) b) :
    RationalHeight (countedIndependentKeySampler p l s).1.2.1 b := by
  unfold countedIndependentKeySampler
  dsimp only
  split
  · exact rationalHeight_zero.mono (Nat.zero_le b)
  · rename_i i _
    exact hs i

lemma countedIndependentKeyFairSeed_fraction_height (b : ℕ) (s : IndependentKeyFairSeed n b) (i : Fin n) :
    RationalHeight ((countedIndependentKeyFairSeed b s).1.2 i) b :=
  gridPoint_height b (countedFairBitsIndex b (s.2 i)).1

theorem countedScalarKeyRecursion_height {Seed : Type*}
    (rows : Vector (List ℚ) n) (p : Fin n → ℚ) (F : Seed → ((Fin n → ℚ) × (Fin n → ℚ)))
    (m Y P Pp U Z b R : ℕ)
    (hm : ∀ i, (rows.get i).length ≤ m) (hP : m ≤ 2^P)
    (hY : ∀ i q, q ∈ rows.get i → RationalHeight q Y) (hp : ∀ i, RationalHeight (p i) Pp)
    (hZ : 2 ≤ Z) (hF : ∀ s i, RationalHeight ((F s).2 i) b)
    (r : ℕ) (hr : r ≤ R) (x : ScalarPlannerListState n ℚ) (hx : x.1.Nodup)
    (hu : RationalHeight x.2.1 (U+(R-r)*b)) (hz : RationalHeight x.2.2 Z)
    (t : SixSampleTree Seed r) :
    RationalHeight ((countedScalarKeyRecursion rows p).sixEstimate r x (sixSampleTreeMap F r t)).1
      (64*(plannerPrimitiveHeight n m Y P Pp U Z b R+1)*sixSampleTreeWork r t) := by
  let D := (countedScalarKeyRecursion rows p).toRecursion.mapSeed F
  let B := plannerPrimitiveHeight n m Y P Pp U Z b R
  let G := fun (j : ℕ) (q : ScalarPlannerListState n ℚ) =>
    q.1.Nodup ∧ RationalHeight q.2.1 (U+(R-j)*b) ∧ RationalHeight q.2.2 Z
  have hframe (j : ℕ) (q : ScalarPlannerListState n ℚ) (hq : G j q) :=
    countedScalarPlannerFrame_height p Pp _ Z hp q hq.1 hq.2.1 hq.2.2 hZ
  have hSample (j : ℕ) (q : ScalarPlannerListState n ℚ) (hq : G j q) (s : Seed) :
      (D.sample q s).2.2.Nodup ∧ RationalHeight (D.sample q s).2.1 b := by
    let frame := (countedScalarPlannerFrame p q).1
    change (countedIndependentKeySampler p frame.active (F s)).1.2.2.Nodup ∧
      RationalHeight (countedIndependentKeySampler p frame.active (F s)).1.2.1 b
    exact ⟨countedIndependentKeySampler_nodup p frame.active
      (countedScalarPlannerFrame_active_nodup p q hq.1) (F s),
      countedIndependentKeySampler_fraction_height p frame.active (F s) b (hF s)⟩
  have hBase (j : ℕ) (q : ScalarPlannerListState n ℚ) (_ : j ≤ R) (hq : G j q) :
      RationalHeight (D.emptyValue q) B ∧ RationalHeight (D.offset q) B := by
    have h := hframe j q hq
    have hM := Nat.mul_le_mul_right b (Nat.sub_le R j)
    refine ⟨h.2.2.2.1.mono ?_, h.2.2.2.2.1.mono ?_⟩ <;>
      dsimp [B, plannerPrimitiveHeight] <;> omega
  have hPay (j : ℕ) (q : ScalarPlannerListState n ℚ) (s : Seed) (a : ℚ) (A : ℕ) (_ : j ≤ R)
      (hq : G j q) (ha : RationalHeight a A) : RationalHeight (D.payoff q (D.sample q s) a) (B+A) := by
    have ho := (hSample j q hq s).1
    have hPos : RationalHeight (max 0 a) A := by
      simpa only [max_self] using (rationalHeight_zero.mono (Nat.zero_le A)).max ha
    have h := countedScalarPlannerPayoff_height rows p (D.sample q s) (max 0 a) m Y P Pp A hm hP hY hp ho hPos
    exact h.mono (by dsimp [B, plannerPrimitiveHeight]; omega)
  have hChild (j : ℕ) (q : ScalarPlannerListState n ℚ) (s : Seed) (l : ℕ) (hjr : j ≤ R)
      (hq : G j q) (_ : D.isEmpty q = false) (hl : l < j) : G l (D.child q (D.sample q s)) := by
    have hs := hSample j q hq s
    have h := hframe j q hq
    have hU := h.1.mul (rationalHeight_unitClamp hs.2)
    have hM := Nat.mul_le_mul_right b (show R-j+1 ≤ R-l by omega)
    rw [Nat.add_mul, Nat.one_mul] at hM
    exact ⟨hs.1,hU.mono (by omega),h.2.1⟩
  have hLower (j l : ℕ) (q : ScalarPlannerListState n ℚ) (hl : l≤j) (hq : G j q) : G l q := by
    have hM := Nat.mul_le_mul_right b (show R-j≤R-l by omega)
    exact ⟨hq.1,hq.2.1.mono (by omega),hq.2.2⟩
  rw [CountedPlannerRecursion.sixEstimate_value, ← sixSampleEstimate_mapSeed]
  exact sixSampleEstimate_rationalHeight D G R B hBase hPay hLower hChild r hr x ⟨hx,hu,hz⟩ t


theorem countedScalarKeyRecursion_fair_height (rows : Vector (List ℚ) n) (p : Fin n → ℚ)
    (m Y P Pp U Z b r : ℕ) (hm : ∀ i,(rows.get i).length≤m) (hP : m≤2^P)
    (hY : ∀ i q,q∈rows.get i → RationalHeight q Y) (hp : ∀ i,RationalHeight (p i) Pp)
    (hZ : 2≤Z) (x : ScalarPlannerListState n ℚ) (hx : x.1.Nodup)
    (hu : RationalHeight x.2.1 U) (hz : RationalHeight x.2.2 Z)
    (t : SixSampleTree (IndependentKeyFairSeed n b) r) :
    RationalHeight ((countedScalarKeyRecursion rows p).sixEstimate r x
      (sixSampleTreeMap (fun s => (countedIndependentKeyFairSeed b s).1) r t)).1
      (64*(plannerPrimitiveHeight n m Y P Pp U Z b r+1)*13^r) := by
  have h := countedScalarKeyRecursion_height rows p (fun s => (countedIndependentKeyFairSeed b s).1)
    m Y P Pp U Z b r hm hP hY hp hZ (countedIndependentKeyFairSeed_fraction_height b) r le_rfl x hx
    (by simpa only [Nat.sub_self,zero_mul,Nat.add_zero] using hu) hz t
  exact h.mono (Nat.mul_le_mul_left _ (sixSampleTreeWork_le r t))

end ProphetSecretary.Statistics
