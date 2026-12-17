import ProphetSecretary.Model.OuterPilotScale

/-!
# Scale bounds for the shared outer pilot

At positive observed scale `B`, the cap is `128 B`. Closed and strict
population tails at `B` imply the normalized maximum bounds.
-/

open MeasureTheory Set
open scoped NNReal

namespace ProphetSecretary.Model.Instance
variable {n : ℕ}

def sharedPilotCap (B : ℝ≥0) : ℝ≥0 := 128*B

lemma sharedPilot_maximum_lower (B : ℝ≥0) (z : ℝ) :
    (B:ℝ)*(if (B:ℝ)≤z then 1 else 0)≤min (max 0 z) (sharedPilotCap B:ℝ) := by
  have hH : (B:ℝ)≤(sharedPilotCap B:ℝ) := by
    change (B:ℝ)≤128*(B:ℝ)
    exact le_mul_of_one_le_left B.property (by norm_num)
  split_ifs with h
  · rw [mul_one]
    exact le_min (h.trans (le_max_right _ _)) hH
  · rw [mul_zero]
    exact le_min (le_max_left _ _) (sharedPilotCap B).property

lemma sharedPilot_maximum_upper (B : ℝ≥0) (z : ℝ) :
    min z (sharedPilotCap B:ℝ)≤B+(sharedPilotCap B:ℝ)*(if (B:ℝ)<z then 1 else 0) := by
  split_ifs with h
  · rw [mul_one]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left B.property)
  · rw [mul_zero,add_zero]
    exact (min_le_left _ _).trans (le_of_not_gt h)

lemma sharedPilot_expectedMaximum_sandwich (P : Instance n)
    (hP : Integrable maximum P.valuesLaw) (B : ℝ≥0) :
    (B:ℝ)*P.valuesLaw.real {x | (B:ℝ)≤maximum x}≤(P.cap (sharedPilotCap B)).expectedMaximum ∧
    (P.cap (sharedPilotCap B)).expectedMaximum≤B+(sharedPilotCap B:ℝ)*P.valuesLaw.real {x | (B:ℝ)<maximum x} := by
  let A := {x : Fin n → ℝ | (B:ℝ)≤maximum x}
  let D := {x : Fin n → ℝ | (B:ℝ)<maximum x}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_maximum
  have hD : MeasurableSet D := measurableSet_lt measurable_const measurable_maximum
  have hAI : Integrable (A.indicator (fun _ => (1:ℝ))) P.valuesLaw := (integrable_const 1).indicator hA
  have hDI : Integrable (D.indicator (fun _ => (1:ℝ))) P.valuesLaw := (integrable_const 1).indicator hD
  have hCapI : Integrable (fun x => min (maximum x) (sharedPilotCap B:ℝ)) P.valuesLaw := hP.inf (integrable_const _)
  simp_rw [P.cap_expectedMaximum]
  constructor
  · have h := integral_mono (hAI.const_mul (B:ℝ)) hCapI (fun x => by
      have hPoint := sharedPilot_maximum_lower B (maximum x)
      simpa only [A,Set.indicator_apply,Set.mem_setOf_eq,max_eq_right (maximum_nonnegative _)] using hPoint)
    simpa only [integral_const_mul,integral_indicator_const (1:ℝ) hA,smul_eq_mul,mul_one,A] using h
  · have hUI : Integrable (fun x => (B:ℝ)+(sharedPilotCap B:ℝ)*D.indicator (fun _ => (1:ℝ)) x) P.valuesLaw :=
      (integrable_const (B:ℝ)).add (hDI.const_mul (sharedPilotCap B:ℝ))
    have h := integral_mono hCapI hUI (fun x => by
      change min (maximum x) (sharedPilotCap B:ℝ)≤(B:ℝ)+(sharedPilotCap B:ℝ)*D.indicator (fun _ => (1:ℝ)) x
      simpa only [D,Set.indicator_apply,Set.mem_setOf_eq] using sharedPilot_maximum_upper B (maximum x))
    simpa only [integral_add (integrable_const (B:ℝ)) (hDI.const_mul (sharedPilotCap B:ℝ)),integral_const,probReal_univ,one_smul,
      integral_const_mul,integral_indicator_const (1:ℝ) hD,smul_eq_mul,mul_one,one_mul,D] using h

/-- The scale interval in `upouter:capmean`, with `p₀ = 1/256`. -/
theorem sharedPilot_scale_bounds (P : Instance n) (hP : Integrable maximum P.valuesLaw)
    (B : ℝ≥0) (hB : 0<(B:ℝ))
    (hStrict : P.valuesLaw.real {x | (B:ℝ)<maximum x}≤1/128)
    (hClosed : 1/512≤P.valuesLaw.real {x | (B:ℝ)≤maximum x}) :
    1/65536≤(P.cap (sharedPilotCap B)).expectedMaximum/(sharedPilotCap B:ℝ) ∧
    (P.cap (sharedPilotCap B)).expectedMaximum/(sharedPilotCap B:ℝ)≤1/64 ∧
    (sharedPilotCap B:ℝ)≤65536*(P.cap (sharedPilotCap B)).expectedMaximum := by
  have hH : (sharedPilotCap B:ℝ)=128*(B:ℝ) := rfl
  have hH0 : 0<(sharedPilotCap B:ℝ) := by rw [hH]; positivity
  have hSand := P.sharedPilot_expectedMaximum_sandwich hP B
  have hLo := mul_le_mul_of_nonneg_left hClosed B.property
  have hUp := mul_le_mul_of_nonneg_left hStrict hH0.le
  have hLower : (sharedPilotCap B:ℝ)/65536≤(P.cap (sharedPilotCap B)).expectedMaximum := by
    calc
      (sharedPilotCap B:ℝ)/65536=(B:ℝ)*(1/512) := by rw [hH]; ring
      _≤(B:ℝ)*P.valuesLaw.real {x | (B:ℝ)≤maximum x} := hLo
      _≤(P.cap (sharedPilotCap B)).expectedMaximum := hSand.1
  refine ⟨(le_div_iff₀ hH0).mpr (by nlinarith only [hLower]),(div_le_iff₀ hH0).mpr ?_,by nlinarith only [hLower]⟩
  calc
    (P.cap (sharedPilotCap B)).expectedMaximum≤(B:ℝ)+(sharedPilotCap B:ℝ)*P.valuesLaw.real {x | (B:ℝ)<maximum x} := hSand.2
    _≤(B:ℝ)+(sharedPilotCap B:ℝ)*(1/128) := add_le_add (le_refl (B:ℝ)) hUp
    _=(1/64:ℝ)*(sharedPilotCap B:ℝ) := by rw [hH]; ring

end ProphetSecretary.Model.Instance
