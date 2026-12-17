import ProphetSecretary.Analysis.GeometricSearch
import ProphetSecretary.Analysis.SixSampleRate
import ProphetSecretary.Probability.ConfidenceLevel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Precision of the six-sample scalar planner

A geometric search computes the least level meeting the mean-square
budget. The work bound uses `13^2 < 3^5`.
-/

open Set

namespace ProphetSecretary.Statistics
open ProphetSecretary.Analysis

def sixSamplePrecisionRatio {K : Type*} [Field K] (β h : K) : K := h^2/(4*β^2)

lemma sixSamplePrecisionRatio_mem {β h : ℝ} (hβ : 1≤β) (hh : h∈Ioo (0:ℝ) 1) :
    sixSamplePrecisionRatio β h∈Ioo (0:ℝ) 1 := by
  have hb : 0<β := by linarith only [hβ]
  refine ⟨div_pos (sq_pos_of_pos hh.1) (by positivity),?_⟩
  unfold sixSamplePrecisionRatio
  apply (div_lt_one (by positivity : 0<4*β^2)).2
  nlinarith only [hβ,hh.1,hh.2,sq_nonneg (β-1),sq_nonneg h]

lemma sixSamplePrecision_exists {β h : ℝ} (hβ : 1≤β) (hh : h∈Ioo (0:ℝ) 1) :
    ∃ r : ℕ, (1/3:ℝ)^r≤sixSamplePrecisionRatio β h := by
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (sixSamplePrecisionRatio_mem hβ hh).1 (by norm_num : (1/3:ℝ)<1)
  exact ⟨r,hr.le⟩

def countedSixSampleLevel {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β h : K) (H : ∃ r : ℕ, (1/3:K)^r≤sixSamplePrecisionRatio β h) : ℕ × ℕ :=
  let q := countedGeometricLevel (1/3:K) (sixSamplePrecisionRatio β h) (by norm_num) H
  (q.1,q.2+8)

lemma countedSixSampleLevel_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β h : K) (H : ∃ r : ℕ, (1/3:K)^r≤sixSamplePrecisionRatio β h) :
    (countedSixSampleLevel β h H).1=Nat.find H ∧
      (countedSixSampleLevel β h H).2=3*Nat.find H+9 := by
  obtain ⟨h₁,h₂⟩ := countedGeometricLevel_spec (1/3:K) (sixSamplePrecisionRatio β h) (by norm_num) H
  exact ⟨h₁,by change (countedGeometricLevel _ _ _ _).2+8=_; omega⟩

lemma countedSixSampleLevel_error {β h : ℝ} (hβ : 1≤β) (_hh : h∈Ioo (0:ℝ) 1)
    (H : ∃ r : ℕ, (1/3:ℝ)^r≤sixSamplePrecisionRatio β h) :
    β^2*(1/3:ℝ)^(countedSixSampleLevel β h H).1/16≤h^2/64 := by
  rw [(countedSixSampleLevel_spec β h H).1]
  have hPrec := Nat.find_spec H
  unfold sixSamplePrecisionRatio at hPrec
  have hb : 0<β := by linarith only [hβ]
  have hr := mul_le_mul_of_nonneg_left hPrec (sq_nonneg β)
  have he : β^2*(h^2/(4*β^2))=h^2/4 := by field_simp
  rw [he] at hr
  calc
    _ ≤ (h^2/4)/16 := div_le_div_of_nonneg_right hr (by norm_num)
    _ = _ := by ring

lemma countedSixSampleLevel_tree_factor {β h : ℝ} (hβ : 1≤β) (hh : h∈Ioo (0:ℝ) 1)
    (H : ∃ r : ℕ, (1/3:ℝ)^r≤sixSamplePrecisionRatio β h) :
    (13:ℝ)^(countedSixSampleLevel β h H).1≤1728*(β/h)^5 := by
  let r := Nat.find H
  have hr : 0<r := by
    by_contra he
    have hz : r=0 := by omega
    have h := Nat.find_spec H
    rw [show Nat.find H=r from rfl,hz,pow_zero] at h
    exact not_le_of_gt (sixSamplePrecisionRatio_mem hβ hh).2 h
  have hPrev : sixSamplePrecisionRatio β h<(1/3:ℝ)^(r-1) :=
    lt_of_not_ge (Nat.find_min H (by omega))
  have hβ0 : 0<β := by linarith only [hβ]
  have hp : 0<(3:ℝ)^(r-1) := by positivity
  have hP : (1/3:ℝ)^(r-1)=1/(3:ℝ)^(r-1) := by rw [one_div_pow]
  rw [sixSamplePrecisionRatio,hP] at hPrev
  have hc := (div_lt_div_iff₀ (by positivity : 0<4*β^2) hp).mp hPrev
  have hPow : (3:ℝ)^r=3*(3:ℝ)^(r-1) := by
    calc
      _ = (3:ℝ)^(r-1+1) := by congr 1; omega
      _ = _ := pow_succ' _ _
  have hTree : ((13:ℝ)^r)^2≤((3:ℝ)^r)^5 := by
    calc
      _ = (13:ℝ)^(2*r) := by rw [←pow_mul,Nat.mul_comm r 2]
      _ ≤ (3:ℝ)^(5*r) := by exact_mod_cast sixSample_tree_power r
      _ = _ := by rw [←pow_mul,Nat.mul_comm r 5]
  have h3 : (3:ℝ)^r≤12*(β/h)^2 := by
    have hNum : h^2*(3:ℝ)^r≤12*β^2 := by rw [hPow]; nlinarith only [hc]
    rw [show 12*(β/h)^2=12*β^2/h^2 by ring]
    exact (le_div_iff₀ (sq_pos_of_pos hh.1)).2 (by simpa only [mul_comm] using hNum)
  have hRatio : 0≤β/h := (div_pos hβ0 hh.1).le
  have hp5 := pow_le_pow_left₀ (by positivity : 0≤(3:ℝ)^r) h3 5
  have hUpper : ((13:ℝ)^r)^2≤(1728*(β/h)^5)^2 := by
    calc
      _ ≤ ((3:ℝ)^r)^5 := hTree
      _ ≤ (12*(β/h)^2)^5 := hp5
      _ ≤ (1728*(β/h)^5)^2 := by nlinarith [pow_nonneg hRatio 10]
  rw [(countedSixSampleLevel_spec β h H).1]
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 hUpper

end ProphetSecretary.Statistics
