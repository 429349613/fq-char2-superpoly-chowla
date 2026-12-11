import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Exact arithmetic and polynomial root gates for Stepanov

No auxiliary polynomial construction or character-sum estimate is
asserted here. The paper construction uses the explicit numbers below.
-/
namespace SuperPolyChar2.Part56StepanovBudget

open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K]

/-- The two norm square terms at a simple pole have different
parities, and the cross term never changes the leading order. -/
theorem norm_pole_orders (g h : ℤ) :
    2*g ≠ 2*h-1 ∧ min (2*g) (2*h-1) < g+h := by omega

/-- Distinct low weights remain distinct after any shifts by multiples
of q; this is the arithmetic part of Stepanov nonvanishing. -/
theorem weighted_order_separation {q A i j k l u v : ℤ}
    (hA : 2*A+1<q) (hi : 0 ≤ i ∧ i ≤ A) (hj : 0 ≤ j ∧ j ≤ A)
    (hk : 0 ≤ k ∧ k ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1)
    (e : -2*i-k+q*u = -2*j-l+q*v) : i=j ∧ k=l ∧ u=v := by
  have q0 : 0≤q := by omega
  by_cases E : u=v
  · subst v
    omega
  · rcases lt_or_gt_of_ne E with H|H
    · have M : q*(u+1)≤q*v := mul_le_mul_of_nonneg_left (by omega) q0
      rw [mul_add,mul_one] at M
      exfalso
      omega
    · have M : q*(v+1)≤q*u := mul_le_mul_of_nonneg_left (by omega) q0
      rw [mul_add,mul_one] at M
      exfalso
      omega

/-- In parameters 2(A+1)=q and 2B=D+10 the upper row count is
strictly less than the number of auxiliary coefficients. -/
theorem strict_unknown_budget {q D A B : ℤ}
    (hA : 2*(A+1)=q) (hB : 2*B=D+10)
    (hD : 2≤D) (hQ : D^2≤q) :
    2*D*(A+B+4)+4*D*(D-1)<4*(A+1)*(B+1) := by
  have C : 2*D*(A+B+4)+4*D*(D-1)=q*D+5*D^2+12*D := by
    calc _ = (2*(A+1))*D+(2*B)*D+4*D^2+2*D := by ring
         _ = _ := by rw [hA,hB]; ring
  have U : 4*(A+1)*(B+1)=q*D+12*q := by
    calc _ = (2*(A+1))*(2*B+2) := by ring
         _ = _ := by rw [hA,hB]; ring
  have H := mul_nonneg (by omega : 0≤D) (by omega : 0≤D-2)
  rw [C,U]
  nlinarith

/-- The degree charges at zero, one, and infinity add to this exact
quantity after substitution of the chosen Stepanov parameters. -/
theorem pole_charge {q D A B : ℤ} (hA : 2*(A+1)=q) (hB : 2*B=D+10) :
    2*A+3 + q*(2*B+3)=q*D+14*q+1 := by
  calc _ = (2*(A+1))+1+q*((2*B)+3) := by ring
       _ = _ := by rw [hA,hB]; ring

/-- Given the verified count-vs-numerator-degree bridge, this is the
explicit constant; N is the number of affine regular points. -/
theorem count_budget {q D N : ℤ} (hD : 2≤D) (qD : q≤2*D^2)
    (jet : D*N≤q*D+14*q+1) : N-(q-2)≤30*D := by
  have H : D*(N-(q-2))≤30*D^2 := by
    have G := mul_nonneg (by omega : 0≤D-2) (by omega : 0≤D+1)
    nlinarith
  by_contra! e
  have J := mul_lt_mul_of_pos_left e (by omega : 0<D)
  nlinarith

/-- The sum of local root orders on a finite set is bounded by the
actual degree of the nonzero numerator. -/
theorem sum_root_orders_le_degree (S : Finset K) {P : K[X]} (_hP : P≠0) :
    (∑ a∈S, rootMultiplicity a P) ≤ P.natDegree := by
  -- Use the finite support of the multiset of genuine roots.
  calc
    _ ≤ ∑ a ∈ S∪P.roots.toFinset, rootMultiplicity a P :=
      sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun _ _ _ => Nat.zero_le _)
    _ = P.roots.card := by
      simp_rw [←count_roots]
      exact Multiset.sum_count_eq_card (fun a ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _

/-- If all rational abscissae in S have two distinct D-fold branches
and hence local numerator order at least 2D, the ordinary polynomial
degree accounts for their multiplicity exactly once. -/
theorem paired_root_degree_gate (S : Finset K) {P : K[X]} (hP : P≠0) (D : ℕ)
    (H : ∀ u∈S, 2*D≤rootMultiplicity u P) :
    D*(2*S.card)≤P.natDegree := by
  calc
    _ = ∑ u∈S,2*D := by simp [Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ ∑ u∈S, rootMultiplicity u P := sum_le_sum H
    _ ≤ _ := sum_root_orders_le_degree S hP


section LocalNorm

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Power-series-free local norm glue. A root jet of order 2D and
two branch values vanishing to order D force the actual quadratic
norm to vanish to order 2D. This theorem does not construct the jet. -/
theorem norm_div_of_two_branch_jets (t f a b y : R) (D : ℕ)
    (root : t^(2*D) ∣ f-(y^2+y))
    (left : t^D ∣ a+b*y) (right : t^D ∣ a+b*(y+1)) :
    t^(2*D) ∣ a^2+a*b+f*b^2 := by
  have H : t^(2*D) ∣ (a+b*y)*(a+b*(y+1)) := by
    rw [two_mul,pow_add]
    exact mul_dvd_mul left right
  have E : a^2+a*b+f*b^2 = (a+b*y)*(a+b*(y+1))+(f-(y^2+y))*b^2 := by
    linear_combination -(CharP.cast_eq_zero R 2)*a*b*y
  rw [E]
  exact dvd_add H (dvd_mul_of_dvd_left root (b^2))

end LocalNorm

end SuperPolyChar2.Part56StepanovBudget
#print axioms SuperPolyChar2.Part56StepanovBudget.weighted_order_separation
#print axioms SuperPolyChar2.Part56StepanovBudget.strict_unknown_budget
#print axioms SuperPolyChar2.Part56StepanovBudget.count_budget
#print axioms SuperPolyChar2.Part56StepanovBudget.paired_root_degree_gate
#print axioms SuperPolyChar2.Part56StepanovBudget.norm_div_of_two_branch_jets
