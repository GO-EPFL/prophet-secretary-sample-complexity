import ProphetSecretary.Statistics.ScalarKeyDataMeasurability

/-! # Fixed seed banks for data-selected independent-key query levels -/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis ProphetSecretary.Probability

variable {n : ℕ} {k : Fin n → ℕ}

noncomputable def scalarKeyLevel (β h : ℝ) : ℕ :=
  if H : ∃ j : ℕ, (1/3 : ℝ)^j≤sixSamplePrecisionRatio β h then
    (countedSixSampleLevel β h H).1 else 0

lemma scalarKeyLevel_error {β h : ℝ} (hβ : 1≤β) (hh : h∈Ioo (0:ℝ) 1) :
    β^2*(1/3:ℝ)^scalarKeyLevel β h/16≤h^2/64 := by
  rw [scalarKeyLevel,dif_pos (sixSamplePrecision_exists hβ hh)]
  exact countedSixSampleLevel_error hβ hh _

lemma scalarKeyLevel_le_of_error {β h : ℝ} (hβ : 1≤β) (hh : h∈Ioo (0:ℝ) 1)
    {R : ℕ} (hR : β^2*(1/3:ℝ)^R/16≤h^2/64) : scalarKeyLevel β h≤R := by
  let H := sixSamplePrecision_exists hβ hh
  have hR' : (1/3:ℝ)^R≤sixSamplePrecisionRatio β h := by
    unfold sixSamplePrecisionRatio
    apply (le_div_iff₀ (by positivity : 0<4*β^2)).2
    linarith only [hR,show (1/3:ℝ)^R*(4*β^2)=64*(β^2*(1/3:ℝ)^R/16) by ring]
  rw [scalarKeyLevel,dif_pos H,(countedSixSampleLevel_spec β h H).1]
  exact Nat.find_min' H hR'

noncomputable def boundedScalarKeyLevel (R : ℕ) (h : ℝ) (y : ScalarPlannerRows n k)
    (A : Finset (Fin n)) : Fin (R+1) :=
  ⟨min R (scalarKeyLevel (scalarPlannerWeight y A) h), Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma measurable_boundedScalarKeyLevel (R : ℕ) (h : ℝ) :
    Measurable (fun q : ScalarPlannerRows n k × Finset (Fin n) =>
      boundedScalarKeyLevel R h q.1 q.2) := by
  let f : Finset (Fin n) × ((i : Fin n) → Fin (k i+1)) → Fin (R+1) := fun q =>
    ⟨min R (scalarKeyLevel (plannerWeight q.1 (scalarPlannerCountProbability q.2)) h),
      Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hf : Measurable f := measurable_of_countable _
  simpa only [Function.comp_def, f, boundedScalarKeyLevel, scalarPlannerWeight,
    scalarPlannerCountProbability_counts] using
    hf.comp (measurable_plannerActive_data.prodMk (measurable_scalarPlannerPositiveCounts.comp measurable_fst))

abbrev ScalarKeySeedBank (n R copies : ℕ) :=
  (j : Fin (R+1)) → Fin copies → SixSampleTree (IndependentKeySeed n) j.val

noncomputable def scalarKeySeedBankLaw (n R copies : ℕ) : Measure (ScalarKeySeedBank n R copies) :=
  Measure.pi fun j => Measure.pi fun _ => sixSampleTreeLaw (independentKeySeedLaw n) j.val

instance (n R copies : ℕ) : IsProbabilityMeasure (scalarKeySeedBankLaw n R copies) := by
  unfold scalarKeySeedBankLaw
  infer_instance

noncomputable def scalarKeyBankQuery (R : ℕ) (h p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (y : ScalarPlannerRows n k) (x : ScalarPlannerState n)
    (s : ScalarKeySeedBank n R (confidenceCopyCount p H)) : ℝ :=
  let q := scalarPlannerClampRows y
  let j := boundedScalarKeyLevel R h q x.1
  (scalarKeyQueryAtLevel q x j.val p H (s j)).value

set_option maxHeartbeats 1200000 in
theorem measurable_scalarKeyBankQuery (R : ℕ) (h p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p) :
    Measurable (fun q : ScalarPlannerDataState n k × ScalarKeySeedBank n R (confidenceCopyCount p H) =>
      scalarKeyBankQuery R h p H q.1.1 q.1.2 q.2) := by
  let Ω := ScalarPlannerDataState n k × ScalarKeySeedBank n R (confidenceCopyCount p H)
  let lev : Ω → Fin (R+1) := fun q => boundedScalarKeyLevel R h (scalarPlannerClampRows q.1.1) q.1.2.1
  let f (j : Fin (R+1)) (q : Ω) :=
    (scalarKeyQueryAtLevel (scalarPlannerClampRows q.1.1) q.1.2 j.val p H (q.2 j)).value
  have hrows : Measurable (fun q : Ω => q.1.1) := measurable_fst.comp measurable_fst
  have hA : Measurable (fun q : Ω => q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hData : Measurable (fun q : Ω => (scalarPlannerClampRows q.1.1,q.1.2.1)) :=
    (measurable_scalarPlannerClampRows.comp hrows).prodMk hA
  have hlev : Measurable lev := by
    let v : ScalarPlannerRows n k × Finset (Fin n) → Fin (R+1) :=
      fun t => boundedScalarKeyLevel R h t.1 t.2
    let g : Ω → ScalarPlannerRows n k × Finset (Fin n) := fun q =>
      (scalarPlannerClampRows q.1.1,q.1.2.1)
    change Measurable (v ∘ g)
    have hv : Measurable v := measurable_boundedScalarKeyLevel (n := n) (k := k) R h
    have hg : Measurable g := hData
    exact hv.comp hg
  have hf (j : Fin (R+1)) : Measurable (f j) := by
    let g : Ω → ScalarKeyMedianInput n k j.val (confidenceCopyCount p H) :=
      fun q => (q.1,q.2 j)
    have hfst : Measurable (fun q : Ω => q.1) := measurable_fst
    have hsnd : Measurable (fun q : Ω => q.2) := measurable_snd
    have hg : Measurable g := hfst.prodMk ((measurable_pi_apply j).comp hsnd)
    let v : ScalarKeyMedianInput n k j.val (confidenceCopyCount p H) → ℝ := fun t =>
      (scalarKeyQueryAtLevel (scalarPlannerClampRows t.1.1) t.1.2 j.val p H t.2).value
    change Measurable (v ∘ g)
    have hv : Measurable v :=
      measurable_scalarKeyQueryAtLevel_clamped_data (n := n) (k := k) j.val p H
    exact hv.comp hg
  let F (j : Fin (R+1)) (q : Ω) : ℝ := if lev q = j then f j q else 0
  have hF (j : Fin (R+1)) : Measurable (F j) :=
    Measurable.ite (hlev (measurableSet_singleton j)) (hf j) measurable_const
  have hsum : Measurable (fun q : Ω => ∑ j : Fin (R+1), F j q) :=
    Finset.measurable_sum _ (fun j _ => hF j)
  have heq (q : Ω) : (∑ j : Fin (R+1), F j q) = f (lev q) q := by
    rw [Finset.sum_eq_single (lev q)]
    · simp only [F, if_pos rfl]
    · intro j _ hne
      exact if_neg (Ne.symm hne)
    · simp
  change Measurable (fun q : Ω => f (lev q) q)
  simp_rw [← heq]
  exact hsum

/-- The selected block has exactly the required independent-copy law. -/
theorem scalarKeyBankQuery_correct [∀ i, NeZero (k i)]
    (R : ℕ) (h p : ℝ) (H : ∃ j : ℕ, (1/4 : ℝ)^j ≤ p)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (y : ScalarPlannerRows n k) (hy : ∀ i j, y i j ∈ Icc (0 : ℝ) 1)
    (x : ScalarPlannerState n)
    (hR : (scalarPlannerWeight y x.1)^2*(1/3 : ℝ)^R/16 ≤ h^2/64) :
    (scalarKeySeedBankLaw n R (confidenceCopyCount p H)).real
      {s | h < |scalarKeyBankQuery R h p H y x s -
        scalarPlannerValue y (fun i j => (hy i j).1) x|} ≤ p := by
  let β := scalarPlannerWeight y x.1
  have hβ : 1 ≤ β := scalarPlannerWeight_ge_one y x.1
  let j := boundedScalarKeyLevel R h y x.1
  have hj : j.val = scalarKeyLevel β h :=
    min_eq_right (scalarKeyLevel_le_of_error hβ hh hR)
  have hc := scalarKeyQueryAtLevel_correct y (fun i j => (hy i j).1)
    (fun i j => (hy i j).2) x j.val h p hh.1 hp.1 hp.2 H
    (by rw [hj]; exact scalarKeyLevel_error hβ hh)
  let E := {t | h < |(scalarKeyQueryAtLevel y x j.val p H t).value -
    scalarPlannerValue y (fun i j => (hy i j).1) x|}
  have habs := continuous_abs.measurable.comp
    (hc.1.sub_const (scalarPlannerValue y (fun i j => (hy i j).1) x))
  have hE : MeasurableSet E := measurableSet_lt measurable_const habs
  have hLaw := measurePreserving_eval (fun l : Fin (R+1) =>
    (Measure.pi (fun _ : Fin (confidenceCopyCount p H) =>
      sixSampleTreeLaw (independentKeySeedLaw n) l.val))) j
  unfold scalarKeyBankQuery
  dsimp only
  rw [scalarPlannerClampRows_eq y hy]
  change (scalarKeySeedBankLaw n R (confidenceCopyCount p H)).real ((fun s => s j) ⁻¹' E) ≤ _
  rw [← map_measureReal_apply hLaw.measurable hE]
  rw [show (scalarKeySeedBankLaw n R (confidenceCopyCount p H)).map (fun s => s j) = _ from hLaw.map_eq]
  exact hc.2.1

end ProphetSecretary.Statistics
