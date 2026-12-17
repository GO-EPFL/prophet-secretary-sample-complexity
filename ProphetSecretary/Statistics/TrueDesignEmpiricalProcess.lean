import ProphetSecretary.Statistics.EmpiricalReverseProcess
import ProphetSecretary.Statistics.EmpiricalReverseBudgets

/-!
# Centered empirical errors at fixed true continuations

The thresholds are deterministic when the arrival clocks are fixed.
Revealing the independent training coordinates in any order therefore
produces a martingale with deterministic premium budget.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace ProphetSecretary.Model
open ProphetSecretary.Probability
variable {n k : ℕ}

noncomputable def fixedPremiumJump (P : Instance n) (e : Fin (n*k) ≃ Fin n × Fin k)
    (θ : Fin n → ℝ) (r : ℕ) (a : (Fin n × Fin k) → ℝ) : ℝ :=
  if hr : r<n*k then P.empiricalPremiumJump k (e ⟨r,hr⟩).1 (θ (e ⟨r,hr⟩).1) (a (e ⟨r,hr⟩)) else 0

noncomputable def fixedPremiumProcess (P : Instance n) (e : Fin (n*k) ≃ Fin n × Fin k)
    (θ : Fin n → ℝ) (r : ℕ) (a : (Fin n × Fin k) → ℝ) : ℝ :=
  ∑ j∈Finset.range (min r (n*k)), fixedPremiumJump P e θ j a

lemma fixedPremiumFiltration_eq (e : Fin (n*k) ≃ Fin n × Fin k) (r : ℕ) :
    coordinateRevealFiltration e r=revealedCoordinateSigma (coordinatesBefore e r) :=
  (revealedCoordinateSigma_eq_piFinset _).symm

lemma fixedPremiumProcess_zero (P : Instance n) (e : Fin (n*k) ≃ Fin n × Fin k) (θ : Fin n → ℝ) :
    fixedPremiumProcess P e θ 0=0 := by funext a; simp [fixedPremiumProcess]

lemma fixedPremiumProcess_increment (P : Instance n) (e : Fin (n*k) ≃ Fin n × Fin k) (θ : Fin n → ℝ) (r : ℕ) :
    fixedPremiumProcess P e θ (r+1)-fixedPremiumProcess P e θ r=fixedPremiumJump P e θ r := by
  funext a
  by_cases hr : r<n*k
  · simp only [Pi.sub_apply,fixedPremiumProcess,Nat.min_eq_left hr.le,Nat.min_eq_left (Nat.succ_le_of_lt hr),Finset.sum_range_succ]
    ring
  · have hN : n*k≤r := le_of_not_gt hr
    simp only [Pi.sub_apply,fixedPremiumProcess,Nat.min_eq_right hN,Nat.min_eq_right (hN.trans (Nat.le_succ _)),sub_self,
      fixedPremiumJump,dif_neg hr]

lemma fixedPremiumJump_adapted (P : Instance n) (hbound : ∀ i, ∀ᵐ x ∂P.law i,x≤1)
    (e : Fin (n*k) ≃ Fin n × Fin k) (θ : Fin n → ℝ) (r : ℕ) :
    StronglyMeasurable[coordinateRevealFiltration e (r+1)] (fixedPremiumJump P e θ r) := by
  by_cases hr : r<n*k
  · let q := e ⟨r,hr⟩
    let s := coordinatesBefore e (r+1)
    have hq : q∈s := by
      change e ⟨r,hr⟩∈coordinatesBefore e (r+1)
      rw [coordinatesBefore_succ _ hr]
      exact Finset.mem_insert_self _ _
    have hm : @Measurable ((Fin n × Fin k) → ℝ) ℝ (revealedCoordinateSigma s) Real.measurableSpace
        (fun a => P.empiricalPremiumJump k q.1 (θ q.1) (a q)) := by
      have hJ : Measurable (fun x : ℝ => P.empiricalPremiumJump k q.1 (θ q.1) x) := by
        have h := P.measurable_empiricalPremiumJump_product q.1 (hbound q.1) k (measurable_const : Measurable fun _ : Unit => θ q.1)
        exact h.comp ((measurable_const : Measurable fun _ : ℝ => ()).prodMk measurable_id)
      exact hJ.comp (coordinate_revealed_measurable hq)
    have hStrong : StronglyMeasurable[revealedCoordinateSigma s] (fun a => P.empiricalPremiumJump k q.1 (θ q.1) (a q)) := by
      letI := revealedCoordinateSigma s
      exact hm.stronglyMeasurable
    rw [fixedPremiumFiltration_eq]
    have he : fixedPremiumJump P e θ r=(fun a => P.empiricalPremiumJump k q.1 (θ q.1) (a q)) := by
      funext a
      simp only [fixedPremiumJump,dif_pos hr]
      rfl
    rw [he]
    exact hStrong
  · have he : fixedPremiumJump P e θ r=(fun _ => 0) := by funext a; exact dif_neg hr
    rw [he]
    exact stronglyMeasurable_const

lemma fixedPremiumProcess_adapted (P : Instance n) (hbound : ∀ i, ∀ᵐ x ∂P.law i,x≤1)
    (e : Fin (n*k) ≃ Fin n × Fin k) (θ : Fin n → ℝ) :
    StronglyAdapted (coordinateRevealFiltration e) (fixedPremiumProcess P e θ) := by
  intro r
  letI : MeasurableSpace ((Fin n × Fin k) → ℝ) := coordinateRevealFiltration e r
  change StronglyMeasurable (fun a => ∑ j∈Finset.range (min r (n*k)),fixedPremiumJump P e θ j a)
  have hSum : StronglyMeasurable (∑ j∈Finset.range (min r (n*k)),fixedPremiumJump P e θ j) := by
    apply Finset.stronglyMeasurable_sum
    intro j hj
    have hjr : j+1≤r := Nat.succ_le_of_lt ((Finset.mem_range.mp hj).trans_le (Nat.min_le_left r (n*k)))
    exact (fixedPremiumJump_adapted P hbound e θ j).mono ((coordinateRevealFiltration e).mono hjr)
  convert hSum using 1
  ext a
  simp only [Finset.sum_apply]

lemma fixedPremiumProcess_bounded (P : Instance n) (hbound : ∀ i, ∀ᵐ x ∂P.law i,x≤1)
    (e : Fin (n*k) ≃ Fin n × Fin k) (θ : Fin n → ℝ) (hθ : ∀ i,0≤θ i) (r : ℕ) :
    ∀ᵐ a ∂P.trainingCoordinateLaw k, |fixedPremiumProcess P e θ r a|≤(n*k:ℕ)*(k:ℝ)⁻¹ := by
  have hData : ∀ᵐ a ∂P.trainingCoordinateLaw k, ∀ q : Fin n × Fin k,0≤a q ∧ a q≤1 := by
    rw [ae_all_iff]
    intro q
    exact (measurePreserving_eval (fun q : Fin n × Fin k => P.law q.1) q).quasiMeasurePreserving.ae
      ((P.nonnegative q.1).and (hbound q.1))
  filter_upwards [hData] with a ha
  unfold fixedPremiumProcess
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j∈Finset.range (min r (n*k)), (k:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN : j<n*k := (Finset.mem_range.mp hj).trans_le (Nat.min_le_right _ _)
      rw [fixedPremiumJump,dif_pos hjN]
      exact P.empiricalPremiumJump_abs_le_unit _ (hbound _) k (hθ _) (ha _).1 (ha _).2
    _ = (min r (n*k):ℕ)*(k:ℝ)⁻¹ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_right r (n*k)) (by positivity)

lemma fixedPremiumJump_condExp (P : Instance n) (hbound : ∀ i, ∀ᵐ x ∂P.law i,x≤1)
    (e : Fin (n*k) ≃ Fin n × Fin k) (θ : Fin n → ℝ) (hθ : ∀ i,0≤θ i) {r : ℕ} (hr : r<n*k) :
    let μ := P.trainingCoordinateLaw k
    let ℱ := coordinateRevealFiltration e
    μ[fixedPremiumJump P e θ r | ℱ r] =ᵐ[μ] 0 ∧
      (∀ᵐ a ∂μ, (μ[(fun a => fixedPremiumJump P e θ r a ^ 2) | ℱ r]) a≤
        positivePremium (P.law (e ⟨r,hr⟩).1) 1 (θ (e ⟨r,hr⟩).1)/(k:ℝ)^2) := by
  let q := e ⟨r,hr⟩
  let s := coordinatesBefore e r
  have h := P.empiricalFreshJump_conditional_moments q (hbound q.1) s (coordinatesBefore_fresh _ hr)
    (measurable_const : Measurable fun _ : (Fin n × Fin k) → ℝ => θ q.1) (fun _ => hθ q.1) (fun _ => rfl)
  dsimp only at h ⊢
  rw [fixedPremiumFiltration_eq]
  have he : fixedPremiumJump P e θ r=(fun a => P.empiricalPremiumJump k q.1 (θ q.1) (a q)) := by
    funext a
    simp only [fixedPremiumJump,dif_pos hr]
    rfl
  rw [he]
  exact ⟨h.1,h.2.1⟩

/-- Fixed true continuation levels give a martingale under the actual
independent sample array law. -/
theorem fixedPremiumProcess_martingale (P : Instance n) (hbound : ∀ i, ∀ᵐ x ∂P.law i,x≤1)
    (e : Fin (n*k) ≃ Fin n × Fin k) (θ : Fin n → ℝ) (hθ : ∀ i,0≤θ i) :
    Martingale (fixedPremiumProcess P e θ) (coordinateRevealFiltration e) (P.trainingCoordinateLaw k) := by
  have hA := fixedPremiumProcess_adapted P hbound e θ
  have hI (r : ℕ) : Integrable (fixedPremiumProcess P e θ r) (P.trainingCoordinateLaw k) := by
    apply Integrable.of_bound ((hA r).mono ((coordinateRevealFiltration e).le r)).aestronglyMeasurable
      ((n*k:ℕ)*(k:ℝ)⁻¹)
    filter_upwards [fixedPremiumProcess_bounded P hbound e θ hθ r] with a ha
    simpa only [Real.norm_eq_abs] using ha
  apply martingale_of_condExp_sub_eq_zero_nat hA hI
  intro r
  rw [fixedPremiumProcess_increment]
  by_cases hr : r<n*k
  · exact (fixedPremiumJump_condExp P hbound e θ hθ hr).1
  · have he : fixedPremiumJump P e θ r=(fun _ => 0) := by funext a; exact dif_neg hr
    rw [he]
    change (P.trainingCoordinateLaw k)[(0 : ((Fin n × Fin k) → ℝ) → ℝ) | coordinateRevealFiltration e r] =ᵐ[P.trainingCoordinateLaw k] 0
    rw [condExp_zero]

end ProphetSecretary.Model
