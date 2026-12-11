import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

/-! # The generic binary Artin–Schreier quadratic field -/
namespace SuperPolyChar2.Part56NativeASField

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

private theorem degree_add_of_lt {a b : RatFunc K} (h : b.intDegree < a.intDegree)
    (ha : a ≠ 0) : (a+b).intDegree = a.intDegree := by
  have hab : a+b ≠ 0 := by
    intro H
    have A : a = -b := eq_neg_of_add_eq_zero_left H
    have B := congrArg RatFunc.intDegree A
    rw [RatFunc.intDegree_neg] at B
    omega
  have H := RatFunc.intDegree_add_le hab
  have E : (a+b)+(-b)=a := by ring
  have h' : (a+b)+(-b) ≠ 0 := by rwa [E]
  have H' := RatFunc.intDegree_add_le h'
  rw [E,RatFunc.intDegree_neg] at H'
  omega

/-- Odd positive pole order at infinity excludes every rational AS preimage. -/
theorem not_as_of_degree_one (a : RatFunc K) (ha : a.intDegree = 1) (z : RatFunc K) :
    z^2+z ≠ a := by
  intro H
  have hz : z ≠ 0 := by
    intro hz
    have ha' : a = 0 := by simpa [hz] using H.symm
    rw [ha',RatFunc.intDegree_zero] at ha
    omega
  have h2 : (z^2).intDegree = z.intDegree+z.intDegree := by
    rw [pow_two,RatFunc.intDegree_mul hz hz]
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hsum : z^2+z ≠ 0 := H ▸ ha0
  have hu := RatFunc.intDegree_add_le hsum
  rw [h2,H,ha] at hu
  have hp : 0 < z.intDegree := by omega
  have he := degree_add_of_lt (a := z^2) (b := z) (by omega) (pow_ne_zero _ hz)
  rw [h2,H,ha] at he
  omega

def rhs (c : K) : RatFunc K := RatFunc.X+RatFunc.C c/RatFunc.X^2

theorem rhs_degree (c : K) : (rhs c).intDegree = 1 := by
  by_cases h : c = 0
  · simp [rhs,h]
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hC : RatFunc.C c ≠ 0 := fun hc => h (RatFunc.C_injective (by simpa using hc))
  have d : (RatFunc.C c / (RatFunc.X : RatFunc K)^2).intDegree = -2 := by
    rw [RatFunc.intDegree_div hC (pow_ne_zero _ hx),pow_two,RatFunc.intDegree_mul hx hx]
    simp
  unfold rhs
  rw [degree_add_of_lt (by rw [d,RatFunc.intDegree_X]; decide) hx,RatFunc.intDegree_X]

theorem rhs_not_as (c : K) (z : RatFunc K) : z^2+z ≠ rhs c :=
  not_as_of_degree_one _ (rhs_degree c) z

/-- The actual generic quadratic polynomial, in a new variable over K(X). -/
def poly (c : K) : Polynomial (RatFunc K) := X^2+X-C (rhs c)

theorem poly_degree (c : K) : (poly c).natDegree = 2 := by
  have h : (X:Polynomial (RatFunc K)).natDegree <
      ((X:Polynomial (RatFunc K))^2).natDegree := by simp [natDegree_pow]
  have h2 : ((X:Polynomial (RatFunc K))^2+X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt h]
    simp [natDegree_pow]
  unfold poly
  rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt]
  · exact h2
  · simp [h2]

theorem poly_irreducible (c : K) : Irreducible (poly c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [poly_degree]
  intro z hz
  apply rhs_not_as c z
  apply sub_eq_zero.mp
  simpa [IsRoot,poly] using hz

instance (c : K) : Fact (Irreducible (poly c)) := ⟨poly_irreducible c⟩

/-- The actual generic function field obtained by adjoining the AS ordinate. -/
abbrev Extension (c : K) := AdjoinRoot (poly c)

theorem extension_degree (c : K) : Module.finrank (RatFunc K) (Extension c)=2 := by
  change Module.finrank (RatFunc K) ((Polynomial (RatFunc K)) ⧸ Ideal.span {poly c}) = 2
  rw [finrank_quotient_span_eq_natDegree,poly_degree]

theorem root_relation (c : K) :
    let z : Extension c := AdjoinRoot.root (poly c)
    z^2+z = algebraMap (RatFunc K) (Extension c) (rhs c) := by
  dsimp only
  apply sub_eq_zero.mp
  have he := AdjoinRoot.eval₂_root (poly c)
  conv at he => enter [1,3]; rw [poly]
  simpa only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C,
    AdjoinRoot.algebraMap_eq] using he
end
end SuperPolyChar2.Part56NativeASField
#print axioms SuperPolyChar2.Part56NativeASField.rhs_not_as

#print axioms SuperPolyChar2.Part56NativeASField.poly_irreducible
#print axioms SuperPolyChar2.Part56NativeASField.extension_degree
#print axioms SuperPolyChar2.Part56NativeASField.root_relation


