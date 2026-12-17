import ProphetSecretary.Model.PolicySeedTransport
import ProphetSecretary.Model.CapAcceptanceImprovement
import ProphetSecretary.Model.UniformPolicyMixture

/-! # Scalar payoffs under independent seed transport -/

open MeasureTheory
namespace ProphetSecretary.Model
variable {n : ℕ}


lemma RandomizedPolicy.pullbackSeed_scalarObjective (π : RandomizedPolicy n)
    {B : Type} [MeasurableSpace B] (ν : Measure B) [IsProbabilityMeasure ν]
    (f : B → π.Seed) (hf : Measurable f) (hLaw : MeasurePreserving f ν π.seedLaw)
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw) (w c : ℝ) :
    (π.pullbackSeed ν f hf).scalarObjective P w c=π.scalarObjective P w c := by
  rw [(π.pullbackSeed ν f hf).scalarObjective_eq P hP,π.scalarObjective_eq P hP,
    π.pullbackSeed_expectedReward ν f hf hLaw P,π.pullbackSeed_expectedDuration ν f hf hLaw P]

/-- Fresh seeds unused by the exact threshold rule do not change its scalar value. -/
lemma Instance.canonicalCapped_scalarObjective_seed_invariant {B : Type} [MeasurableSpace B]
    (Q P : Instance n) (hQ : Integrable Instance.maximum Q.valuesLaw)
    (hP : Integrable Instance.maximum P.valuesLaw) (ν : Measure B) [IsProbabilityMeasure ν]
    (z : ℝ) (hz : 0≤z) :
    (RandomizedPolicy.ofRule ν (canonicalCappedPolicy Q z : Policy B n)
      (canonicalCappedPolicy_isMeasurable Q hQ hz)).scalarObjective P 1 z=
      (Q.canonicalCappedRandomizedPolicy hQ z hz).scalarObjective P 1 z := by
  have hConst : MeasurePreserving (fun _ : B => ()) ν (Measure.dirac ()) := ⟨measurable_const,by simp⟩
  exact (Q.canonicalCappedRandomizedPolicy hQ z hz).pullbackSeed_scalarObjective ν
    (fun _ => ()) measurable_const hConst P hP 1 z

end ProphetSecretary.Model
