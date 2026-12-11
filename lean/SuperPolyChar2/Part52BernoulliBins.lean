import SuperPolyChar2.Part52BinMoments
import SuperPolyChar2.Part52BinExpansion

/-! # Factoring joint product-law expectations over disjoint sieve bins -/
namespace SuperPolyChar2.Part52BernoulliBins
open Finset Part52BinMoments Part52BinExpansion Part52ProductEnvelope
open scoped Classical

theorem mass_factor {ι J : Type*} (js : Finset J) (B : J→Finset ι)
    (disj : ∀ j∈js, ∀ k∈js, j≠k → Disjoint (B j) (B k))
    (A : Finset ι) (sub : A⊆js.biUnion B) (p : ι→ℝ) :
    (∏ j∈js,bernoulliMass (B j) (A∩B j) p) = bernoulliMass (js.biUnion B) A p := by
  have e1 : js.biUnion (fun j => A∩B j) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hj).1
    · intro hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (sub hx)
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx,hxj⟩⟩
  have e2 : js.biUnion (fun j => B j \ (A∩B j)) = js.biUnion B \ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      obtain ⟨hxj,hn⟩ := mem_sdiff.mp hxj
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,hxj⟩,
        fun hx => hn (mem_inter.mpr ⟨hx,hxj⟩)⟩
    · intro hx
      obtain ⟨h,hn⟩ := mem_sdiff.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hxj,fun H => hn (mem_inter.mp H).1⟩⟩
  unfold bernoulliMass
  rw [prod_mul_distrib]
  have m1 : (∏ j∈js,∏ x∈A∩B j,p x) = ∏ x∈A,p x := by
    rw [←prod_biUnion (fun j hj k hk hne =>
      (disj j hj k hk hne).mono inter_subset_right inter_subset_right),e1]
  have m2 : (∏ j∈js,∏ x∈B j \ (A∩B j),(1-p x)) = ∏ x∈js.biUnion B \ A,(1-p x) := by
    rw [←prod_biUnion (fun j hj k hk hne =>
      (disj j hj k hk hne).mono sdiff_subset sdiff_subset),e2]
  exact congrArg₂ (·*·) m1 m2

theorem expect_product {ι J : Type*} (js : Finset J) (B : J→Finset ι)
    (disj : ∀ j∈js, ∀ k∈js, j≠k → Disjoint (B j) (B k))
    (p : ι→ℝ) (f : J→Finset ι→ℝ) :
    (∑ A∈(js.biUnion B).powerset,bernoulliMass (js.biUnion B) A p*
      ∏ j∈js,f j (A∩B j)) =
    ∏ j∈js,∑ A∈(B j).powerset,bernoulliMass (B j) A p*f j A := by
  rw [expand_bins js B disj]
  apply sum_congr rfl
  intro A hA
  rw [prod_mul_distrib,mass_factor js B disj A (mem_powerset.mp hA)]

theorem expect_gap {ι J : Type*} (js : Finset J) (B : J→Finset ι)
    (disj : ∀ j∈js, ∀ k∈js, j≠k → Disjoint (B j) (B k))
    (p : ι→ℝ) (L U : J→Finset ι→ℝ) :
    (∑ A∈(js.biUnion B).powerset,bernoulliMass (js.biUnion B) A p*
      gap js (fun j => L j (A∩B j)) (fun j => U j (A∩B j))) =
    gap js (fun j => ∑ A∈(B j).powerset,bernoulliMass (B j) A p*L j A)
      (fun j => ∑ A∈(B j).powerset,bernoulliMass (B j) A p*U j A) := by
  classical
  have gap_eq (L U : J→ℝ) : gap js L U =
      ∑ j∈js,(upper js U-upper js (fun i => if i=j then L i else U i)) := by
    have H := lower_as_replacements js L U
    linarith only [H]
  simp_rw [gap_eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  unfold upper
  rw [expect_product js B disj p U]
  rw [show (∑ A∈(js.biUnion B).powerset,
    bernoulliMass (js.biUnion B) A p * ∏ i∈js,(if i=j then L i (A∩B i) else U i (A∩B i))) =
      ∏ i∈js,∑ A∈(B i).powerset,bernoulliMass (B i) A p*(if i=j then L i A else U i A) from
      expect_product js B disj p (fun i A => if i=j then L i A else U i A)]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases hij : i=j <;> simp [hij]

end SuperPolyChar2.Part52BernoulliBins
#print axioms SuperPolyChar2.Part52BernoulliBins.expect_gap
