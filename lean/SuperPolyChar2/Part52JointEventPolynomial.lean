import SuperPolyChar2.Part52JointBernoulliMoments
import SuperPolyChar2.Part52BinExpansion

/-! # Expanding the joint product law on finite event polynomials -/
namespace SuperPolyChar2.Part52JointEventPolynomial
open Finset Part52BinMoments Part52JointBernoulliMoments
open scoped Classical

noncomputable def evalPoly {ι : Type*} (S : Finset ι) (u : Finset ι→ℝ)
    (A : Finset ι) : ℝ :=
  ∑ D∈S.powerset,if D⊆A then u D else 0

noncomputable def modelPoly {ι : Type*} (S : Finset ι) (u : Finset ι→ℝ)
    (p : ι→ℝ) : ℝ :=
  ∑ D∈S.powerset,u D*(∏ i∈D,p i)

theorem joint_event_polynomial {ι : Type*} (S T : Finset ι)
    (ts : T⊆S) (u v : Finset ι→ℝ) (p q : ι→ℝ) (p1 : ∀ i∈T,p i≠1) :
    (∑ A∈S.powerset,bernoulliMass S A p*evalPoly S u A*
        modelPoly T v (conditionalProb A p q)) =
      ∑ D∈S.powerset,∑ C∈T.powerset,if Disjoint D C then
          (u D*v C)*((∏ i∈D,p i)*(∏ i∈C,q i)) else 0 := by
  have pt (A : Finset ι) :
      bernoulliMass S A p*evalPoly S u A*modelPoly T v (conditionalProb A p q) =
        ∑ D∈S.powerset,∑ C∈T.powerset,
          if D⊆A then (u D*v C)*(bernoulliMass S A p*(∏ i∈C,conditionalProb A p q i)) else 0 := by
    unfold evalPoly modelPoly
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro C _
    by_cases h : D⊆A
    · simp [h]
      ring
    · simp [h]
  simp_rw [pt]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hd
  rw [sum_comm]
  apply sum_congr rfl
  intro C hc
  have hh : (∑ A∈S.powerset,
          if D⊆A then (u D*v C)*(bernoulliMass S A p*(∏ i∈C,conditionalProb A p q i)) else 0) =
      (u D*v C)*∑ A∈S.powerset.filter (fun A => D⊆A),
        bernoulliMass S A p*(∏ i∈C,conditionalProb A p q i) := by
    rw [←sum_filter,mul_sum]
  rw [hh,joint_containment ((mem_powerset.mp hc).trans ts) (mem_powerset.mp hd) p q
    (fun i hi => p1 i (mem_powerset.mp hc hi))]
  split_ifs <;> simp

end SuperPolyChar2.Part52JointEventPolynomial
#print axioms SuperPolyChar2.Part52JointEventPolynomial.joint_event_polynomial
