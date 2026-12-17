import ProphetSecretary.Statistics.OuterCutoffLaw
import ProphetSecretary.Probability.FiniteOrderStatistic
import ProphetSecretary.Probability.SharedPilotCounts

/-!
# The two order statistics of the shared pilot

The minimum and the scale order statistic use the same tagged maxima.
The population CDF score commutes with taking the scale order statistic.
-/

open MeasureTheory Set
open scoped Classical

namespace ProphetSecretary.Statistics.SharedPilot
open ProphetSecretary.Model ProphetSecretary.Probability

/-- One-based scale rank, the ceiling of `m / 256`. -/
def scaleRank (m : ℕ) : ℕ := (m+255)/256

lemma scaleRank_pos {m : ℕ} (hm : 1≤m) : 0<scaleRank m := by
  unfold scaleRank
  omega

lemma scaleRank_le {m : ℕ} (hm : 1≤m) : scaleRank m≤m := by
  unfold scaleRank
  omega

lemma scaleRank_lower (m : ℕ) : (m:ℝ)/256≤(scaleRank m:ℝ) := by
  have h : m≤256*scaleRank m := by unfold scaleRank; omega
  have hr : (m:ℝ)≤256*(scaleRank m:ℝ) := by exact_mod_cast h
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<256)).mpr
  simpa only [mul_comm] using hr

lemma scaleRank_upper {m : ℕ} (hm : 768≤m) : (scaleRank m:ℝ)≤(m:ℝ)/192 := by
  have h : 192*scaleRank m≤m := by unfold scaleRank; omega
  have hr : 192*(scaleRank m:ℝ)≤(m:ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<192)).mpr
  simpa only [mul_comm] using hr

lemma sampleOrderStatistic_map {ι α β : Type*} [Fintype ι] [LinearOrder α] [LinearOrder β]
    (r : ℕ) (hr : 0<r) (hN : r≤Fintype.card ι) (f : α → β) (hf : Monotone f) (x : ι → α) :
    f (sampleOrderStatistic r hr hN x)=sampleOrderStatistic r hr hN (f ∘ x) := by
  unfold sampleOrderStatistic
  rw [Finset.apply_sup'_eq_sup'_comp _ f (fun a b => hf.map_sup a b)]
  congr 1
  funext A
  exact Finset.apply_inf'_eq_inf'_comp _ f (fun a b => hf.map_inf a b)

lemma sampleOrderStatistic_eq_coordinate {ι α : Type*} [Fintype ι] [LinearOrder α]
    (r : ℕ) (hr : 0<r) (hN : r≤Fintype.card ι) (x : ι → α) :
    ∃ i, sampleOrderStatistic r hr hN x=x i := by
  unfold sampleOrderStatistic
  obtain ⟨A,_,hA⟩ := Finset.exists_mem_eq_sup'
    (Finset.attach_nonempty_iff.mpr (orderSubsets_nonempty hN))
    (fun A : {A : Finset ι // A∈orderSubsets ι r} => A.val.inf' (orderSubset_nonempty hr A.property) x)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (orderSubset_nonempty hr A.property) x
  exact ⟨i,hA.trans hi⟩

noncomputable def scaleTagged {n m : ℕ} (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) : TaggedValue :=
  sampleOrderStatistic (scaleRank m) (scaleRank_pos hm) (by simpa using scaleRank_le hm)
    (fun r => outerTaggedMaximum hn (taggedTrainingRows p.1 p.2 r))

lemma measurable_scaleTagged {n m : ℕ} (hn : 0<n) (hm : 1≤m) :
    Measurable (scaleTagged hn hm) :=
  (measurable_sampleOrderStatistic _ _ _).comp
    (measurable_pi_lambda _ (fun r => (measurable_outerTaggedMaximum hn).comp
      ((measurable_pi_apply r).comp (measurable_taggedTrainingRows (n:=n) (q:=m)))))

lemma cutoff_le_scale {n m : ℕ} (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) :
    toLex (outerCutoff m hm p)≤scaleTagged hn hm p := by
  unfold outerCutoff outerCutoffTaggedRows
  rw [dif_pos hn]
  change Finset.univ.inf' (outerOfferIndices_nonempty (show 0<m by omega))
    (fun r => outerTaggedMaximum hn (taggedTrainingRows p.1 p.2 r))≤_
  let a := fun r => outerTaggedMaximum hn (taggedTrainingRows p.1 p.2 r)
  let c := Finset.univ.inf' (outerOfferIndices_nonempty (show 0<m by omega)) a
  have ha (i : Fin m) : c≤a i := Finset.inf'_le a (Finset.mem_univ i)
  rw [scaleTagged,le_sampleOrderStatistic_iff]
  change scaleRank m≤(Finset.univ.filter (fun i => c≤a i)).card
  have hAll : (Finset.univ.filter (fun i => c≤a i))=Finset.univ := by
    ext i
    simp [ha i]
  rw [hAll,Finset.card_univ,Fintype.card_fin]
  exact scaleRank_le hm

lemma scaleTagged_nonnegative {n m : ℕ} (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) (hp : ∀ i r, 0≤p.1 i r) :
    0≤(ofLex (scaleTagged hn hm p)).1 := by
  obtain ⟨r,hr⟩ := sampleOrderStatistic_eq_coordinate (scaleRank m) (scaleRank_pos hm)
    (show scaleRank m≤Fintype.card (Fin m) by simpa using scaleRank_le hm)
    (fun r => outerTaggedMaximum hn (taggedTrainingRows p.1 p.2 r))
  unfold scaleTagged
  rw [hr]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (outerOfferIndices_nonempty hn)
    (fun i => (toLex (taggedTrainingRows p.1 p.2 r i) : TaggedValue))
  unfold outerTaggedMaximum
  rw [hi]
  exact hp i r

lemma scale_score {n m : ℕ} (P : Instance n) (hn : 0<n) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) :
    P.taggedVoidProbability (ofLex (scaleTagged hn hm p))=
      sampleOrderStatistic (scaleRank m) (scaleRank_pos hm) (by simpa using scaleRank_le hm)
        (outerCutoffRoundScores P hn m p) := by
  rw [← P.outerTaggedMaximum_cdf_eq_void hn]
  change orderCDF (P.outerTaggedMaximumLaw hn)
    (sampleOrderStatistic (scaleRank m) (scaleRank_pos hm) (by simpa using scaleRank_le hm)
      (fun r => outerTaggedMaximum hn (taggedTrainingRows p.1 p.2 r)))=_
  have h := sampleOrderStatistic_map (scaleRank m) (scaleRank_pos hm)
    (show scaleRank m≤Fintype.card (Fin m) by simpa using scaleRank_le hm)
    (orderCDF (P.outerTaggedMaximumLaw hn)) (orderCDF_monotone _)
    (fun r => outerTaggedMaximum hn (taggedTrainingRows p.1 p.2 r))
  refine h.trans ?_
  congr 1
  funext r
  exact P.outerTaggedMaximum_cdf_eq_void hn _

end ProphetSecretary.Statistics.SharedPilot
