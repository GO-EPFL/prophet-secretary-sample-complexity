import ProphetSecretary.Model.Truncation
import ProphetSecretary.Model.RankMeasurability
import ProphetSecretary.Model.RankToClockMeasurability

/-! # Value transformations preserve rank and clock observation histories -/

open MeasureTheory Set
open scoped Classical
namespace ProphetSecretary.Model
variable {n : ℕ}

noncomputable def mapRankHistoryValuesBy (g : Fin n → ℝ → ℝ) (H : RankHistory n) : RankHistory n :=
  fun j => (H j).map (fun a => (a.1,g j a.2))

lemma clockHistoryPresent_mapValues (g : Fin n → ℝ → ℝ) (H : History n) :
    clockHistoryPresent (mapHistoryValuesBy g H)=clockHistoryPresent H := by
  ext j
  simp only [clockHistoryPresent,Finset.mem_filter,Finset.mem_univ,true_and,mapHistoryValuesBy]
  cases H j <;> simp [mapObservationValues]

lemma clockHistoryBefore_mapValues (g : Fin n → ℝ → ℝ) (H : History n) (t : ℝ) :
    clockHistoryBefore (mapHistoryValuesBy g H) t=clockHistoryBefore H t := by
  ext j
  simp only [clockHistoryBefore,Finset.mem_filter,Finset.mem_univ,true_and,mapHistoryValuesBy]
  cases H j <;> simp [mapObservationValues]

lemma currentRankFromClock_mapValues (g : Fin n → ℝ → ℝ) (i : Fin n) (H : History n) :
    currentRankFromClock i (mapHistoryValuesBy g H)=currentRankFromClock i H := by
  simp only [currentRankFromClock,clockHistoryPresent_mapValues]

lemma rankHistoryFromClock_mapValues (g : Fin n → ℝ → ℝ) (i : Fin n) (H : History n) :
    rankHistoryFromClock i (mapHistoryValuesBy g H)=mapRankHistoryValuesBy g (rankHistoryFromClock i H) := by
  funext j
  simp only [rankHistoryFromClock,mapHistoryValuesBy,mapRankHistoryValuesBy,clockHistoryBefore_mapValues]
  cases H j <;> rfl

noncomputable def RankPolicy.pullbackValuesBy {Seed NewSeed : Type*}
    (π : RankPolicy Seed n) (s : NewSeed → Seed) (g : NewSeed → Fin n → ℝ → ℝ) : RankPolicy NewSeed n where
  decide r k i x H := π.decide (s r) k i (g r i x) (mapRankHistoryValuesBy (g r) H)

lemma RankPolicy.pullbackValuesBy_rankToClock {Seed NewSeed : Type*}
    (π : RankPolicy Seed n) (s : NewSeed → Seed) (g : NewSeed → Fin n → ℝ → ℝ) :
    (π.pullbackValuesBy s g).rankToClock=π.rankToClock.pullbackValuesBy s g := by
  apply congrArg Policy.mk
  funext r t i x H
  simp only [RankPolicy.rankToClock,RankPolicy.pullbackValuesBy,
    currentRankFromClock_mapValues,rankHistoryFromClock_mapValues]

section Measurability
variable {Ω Seed NewSeed : Type*} [MeasurableSpace Ω] [MeasurableSpace Seed] [MeasurableSpace NewSeed]

lemma measurable_mapRankObservationValues (g : Ω → ℝ → ℝ)
    (hg : Measurable (fun p : Ω × ℝ => g p.1 p.2)) :
    Measurable (fun p : Ω × Option (Fin n × ℝ) => p.2.map (fun a => (a.1,g p.1 a.2))) := by
  rw [measurable_comap_iff]
  let f : ((Ω × Unit) ⊕ (Ω × (Fin n × ℝ))) → Unit ⊕ (Fin n × ℝ) :=
    Sum.elim (fun _ => Sum.inl ()) (fun p => Sum.inr (p.2.1,g p.1 p.2.2))
  have hf : Measurable f := measurable_const.sumElim
    (measurable_inr.comp ((measurable_fst.comp measurable_snd).prodMk
      (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  have hc : Measurable (fun p : Ω × Option (Fin n × ℝ) => (p.1,rankObservationCode p.2)) :=
    measurable_fst.prodMk ((comap_measurable rankObservationCode).comp measurable_snd)
  have h := hf.comp ((MeasurableEquiv.prodSumDistrib Ω Unit (Fin n × ℝ)).measurable.comp hc)
  convert h using 1
  funext p
  rcases p with ⟨r,o⟩
  cases o <;> rfl

lemma measurable_mapRankHistoryValuesBy {r : Ω → NewSeed} {H : Ω → RankHistory n}
    (g : NewSeed → Fin n → ℝ → ℝ) (hr : Measurable r) (hH : Measurable H)
    (hg : ∀ i,Measurable (fun p : NewSeed × ℝ => g p.1 i p.2)) :
    Measurable (fun ω => mapRankHistoryValuesBy (g (r ω)) (H ω)) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_mapRankObservationValues (fun r x => g r i x) (hg i)).comp
    (hr.prodMk ((measurable_pi_apply i).comp hH))

lemma RankPolicy.pullbackValuesBy_isMeasurable (π : RankPolicy Seed n) (hπ : π.IsMeasurable)
    (s : NewSeed → Seed) (hs : Measurable s) (g : NewSeed → Fin n → ℝ → ℝ)
    (hg : ∀ i,Measurable (fun p : NewSeed × ℝ => g p.1 i p.2)) :
    (π.pullbackValuesBy s g).IsMeasurable := by
  let D := NewSeed × (Fin n × (Fin n × (ℝ × RankHistory n)))
  have hr : Measurable (fun p : D => p.1) := measurable_fst
  have hk : Measurable (fun p : D => p.2.1) := by fun_prop
  have hi : Measurable (fun p : D => p.2.2.1) := by fun_prop
  have hx : Measurable (fun p : D => p.2.2.2.1) := by fun_prop
  have hH : Measurable (fun p : D => p.2.2.2.2) := by fun_prop
  have hValue : Measurable (fun p : Fin n × (NewSeed × ℝ) => g p.2.1 p.1 p.2.2) :=
    measurable_from_prod_countable_right hg
  have hCurrent := hValue.comp (hi.prodMk (hr.prodMk hx))
  have hPast := measurable_mapRankHistoryValuesBy g hr hH hg
  exact hπ.comp ((hs.comp hr).prodMk (hk.prodMk (hi.prodMk (hCurrent.prodMk hPast))))

end Measurability
end ProphetSecretary.Model
