import SuperPolyChar2.Part54CBernoulliPolynomial

/-! # Exact joint subset moments of the strip's locally counted three-hit law -/
namespace SuperPolyChar2.Part54CJointRows

open Finset Part54CStripMajorant Part54CBernoulliRows
open scoped Classical BigOperators
variable {I : Type*} [Fintype I]

/-- Complete probability of the indicated local requirements; unrequired
bits are summed out, not forced false. -/
def requiredProb (u : ℝ) (a b c : Bool) : ℝ :=
  if c then (if a || b then 0 else u*(1-u))
  else (if a then u else 1)*(if b then u else 1)

private def allowed (r x : Bool) : ℝ := if r = true ∧ x ≠ true then 0 else 1

private theorem local_marginal (u : ℝ) (a b c : Bool) :
    (∑ x : Bool × Bool × Bool,
      allowed a x.1 * allowed b x.2.1 * allowed c x.2.2 *
        hitMass u x.1 x.2.1 x.2.2) = requiredProb u a b c := by
  cases a <;> cases b <;> cases c <;>
    simp [Fintype.sum_prod_type, allowed, hitMass, requiredProb] <;> ring

private theorem subsetHit_prod (S : Finset I) (x : I→Bool) :
    subsetHit S x = ∏ i : I, allowed (decide (i∈S)) (x i) := by
  classical
  unfold subsetHit
  by_cases H : ∀ i∈S, x i=true
  · rw [ite_eq_left H]
    symm
    apply prod_eq_one
    intro i _
    by_cases hi : i∈S
    · simp [allowed,hi,H i hi]
    · simp [allowed,hi]
  · rw [ite_eq_right H]
    push Not at H
    obtain ⟨i,hi,hn⟩ := H
    symm
    exact Finset.prod_eq_zero (mem_univ i) (by simp [allowed,hi,hn])

private def pack : ((I→Bool) × (I→Bool) × (I→Bool)) ≃
    (I→Bool × Bool × Bool) where
  toFun a i := (a.1 i,a.2.1 i,a.2.2 i)
  invFun x := (fun i=> (x i).1,fun i=> (x i).2.1,fun i=> (x i).2.2)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by intro x; funext i; rfl

/-- The exact joint expectation of three subset indicators factors
over places with the genuine local correlated law. -/
theorem joint_subset (u : I→ℝ) (A B C : Finset I) :
    (∑ a : I→Bool, ∑ b : I→Bool, ∑ c : I→Bool,
      (subsetHit A a*subsetHit B b*subsetHit C c) *
        ∏ j : I, hitMass (u j) (a j) (b j) (c j)) =
      ∏ j : I, requiredProb (u j) (decide (j∈A)) (decide (j∈B)) (decide (j∈C)) := by
  classical
  simp only [subsetHit_prod, ← Finset.prod_mul_distrib]
  let f (i : I) (x : Bool × Bool × Bool) :=
    allowed (decide (i∈A)) x.1*allowed (decide (i∈B)) x.2.1*
      allowed (decide (i∈C)) x.2.2*hitMass (u i) x.1 x.2.1 x.2.2
  calc
    _ = ∑ x : (I→Bool) × (I→Bool) × (I→Bool), ∏ j : I, f j (pack x j) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ x : I→Bool × Bool × Bool, ∏ j : I, f j (x j) :=
      Fintype.sum_equiv pack _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Fintype.prod_sum]
      exact prod_congr rfl (fun i _ => local_marginal _ _ _ _)

/-- Incompatible requirements vanish, and compatible requirements have
the product of the two marginal hits and the hyperbola-hit mass. -/
theorem required_product (u : I→ℝ) (A B C : Finset I) :
    (∏ j : I, requiredProb (u j) (decide (j∈A)) (decide (j∈B)) (decide (j∈C))) =
      if Disjoint C (A∪B) then
        (∏ p∈A,u p)*(∏ p∈B,u p)*(∏ p∈C,u p*(1-u p))
      else 0 := by
  classical
  by_cases H : Disjoint C (A∪B)
  · rw [ite_eq_left H,←Finset.prod_ite_mem_eq A,←Finset.prod_ite_mem_eq B,
      ←Finset.prod_ite_mem_eq C,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hc : i∈C
    · have hn := (Finset.disjoint_left.mp H hc)
      have ha : i∉A := fun ha => hn (mem_union_left _ ha)
      have hb : i∉B := fun hb => hn (mem_union_right _ hb)
      simp [hc,ha,hb,requiredProb]
    · by_cases ha : i∈A <;> by_cases hb : i∈B <;> simp [hc,ha,hb,requiredProb]
  · rw [ite_eq_right H]
    rw [Finset.disjoint_left] at H
    push Not at H
    obtain ⟨i,hi,hj⟩ := H
    apply Finset.prod_eq_zero (mem_univ i)
    rcases mem_union.mp hj with ha|hb
    · simp [hi,ha,requiredProb]
    · simp [hi,hb,requiredProb]

end SuperPolyChar2.Part54CJointRows

#print axioms SuperPolyChar2.Part54CJointRows.joint_subset
#print axioms SuperPolyChar2.Part54CJointRows.required_product
