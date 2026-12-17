import ProphetSecretary.Statistics.IndependentKeySection

/-! # Product density of a non-null independent-key transition -/

open MeasureTheory Set
open scoped Classical BigOperators

namespace ProphetSecretary.Statistics

variable {n : ℕ}

lemma keySectionProbability_product (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) (hi : i∈A) (hB : B⊆A.erase i) (s : ℝ) :
    (∏ j : Fin n, keySectionProbability A B p i j s)=
      plannerMembershipProbability (p i)*s^B.card*
        ∏ j∈A.erase i \ B,(1-plannerMembershipProbability (p j))*(1-s) := by
  have hSub : B⊆A := hB.trans (Finset.erase_subset _ _)
  have hA : (∏ j : Fin n, keySectionProbability A B p i j s)=∏ j∈A,keySectionProbability A B p i j s := by
    symm
    apply Finset.prod_subset (Finset.subset_univ A)
    intro j _ hj
    have hji : j≠i := by intro h; subst j; exact hj hi
    have hjB : j∉B := fun h => hj (hSub h)
    simp only [keySectionProbability,hji,if_false,hjB,hj]
  rw [hA,← Finset.mul_prod_erase A (fun j => keySectionProbability A B p i j s) hi]
  rw [← Finset.prod_sdiff hB]
  have hiF : keySectionProbability A B p i i s=plannerMembershipProbability (p i) := by
    simp only [keySectionProbability,ite_true]
  have hLow : (∏ j∈B,keySectionProbability A B p i j s)=s^B.card := by
    have hf (j) (hj : j∈B) : keySectionProbability A B p i j s=s := by
      have hji := (Finset.mem_erase.mp (hB hj)).1
      simp only [keySectionProbability,hji,if_false,hj,if_true]
    simp_rw [Finset.prod_congr rfl hf,Finset.prod_const]
  have hHigh : (∏ j∈A.erase i \ B,keySectionProbability A B p i j s)=
      ∏ j∈A.erase i \ B,(1-plannerMembershipProbability (p j))*(1-s) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hja := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).2
    have hji := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
    have hjB := (Finset.mem_sdiff.mp hj).2
    simp only [keySectionProbability,hji,if_false,hjB,hja,if_true]
  rw [hiF,hLow,hHigh]
  ring

lemma plannerMembership_weight_cancel (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j) (i : Fin n) (hi : i∈A) (hB : B⊆A.erase i) :
    plannerMembershipProbability (p i)*(∏ j∈A.erase i \ B, (1-plannerMembershipProbability (p j)))=
      4*p i*plannerWeight B p/plannerWeight A p := by
  have hSub : B⊆A := hB.trans (Finset.erase_subset _ _)
  have hbA := (plannerWeight_pos A p hp).ne'
  have hbB := (plannerWeight_pos B p (fun j hj => hp j (hSub hj))).ne'
  have hbe := (plannerWeight_pos (A.erase i) p (fun j hj => hp j (Finset.mem_erase.mp hj).2)).ne'
  have hbD := (plannerWeight_pos (A.erase i \ B) p (fun j hj => hp j (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).2)).ne'
  have hiD : 1+4*p i≠0 := ne_of_gt (by have := hp i hi; positivity)
  have hWeight : plannerWeight A p=(1+4*p i)*plannerWeight (A.erase i \ B) p*plannerWeight B p := by
    unfold plannerWeight
    rw [← Finset.mul_prod_erase A (fun j => 1+4*p j) hi,← Finset.prod_sdiff hB]
    ring
  have hProd : (∏ j∈A.erase i \ B, (1-plannerMembershipProbability (p j)))=
      1/plannerWeight (A.erase i \ B) p := by
    calc
      _ = ∏ j∈A.erase i \ B,1/(1+4*p j) := by
        apply Finset.prod_congr rfl
        intro j hj
        exact one_sub_plannerMembershipProbability (hp j (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).2)
      _ = _ := by simp only [one_div,plannerWeight,Finset.prod_inv_distrib]
  rw [hProd,hWeight,plannerMembershipProbability]
  field_simp

lemma keySectionProbability_density (A B : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ j∈A,0≤p j) (i : Fin n) (hi : i∈A) (hB : B⊆A.erase i) (s : ℝ) :
    (∏ j : Fin n, keySectionProbability A B p i j s)=
      (4*p i*plannerWeight B p/plannerWeight A p)*s^B.card*(1-s)^((A.erase i).card-B.card) := by
  rw [keySectionProbability_product A B p i hi hB s,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_sdiff_of_subset hB]
  calc
    _ = (plannerMembershipProbability (p i)*(∏ j∈A.erase i \ B, (1-plannerMembershipProbability (p j))))*
      s^B.card*(1-s)^((A.erase i).card-B.card) := by ring
    _ = _ := by rw [plannerMembership_weight_cancel A B p hp i hi hB]

end ProphetSecretary.Statistics
